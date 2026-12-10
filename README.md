# Hotel Automation Agent

An autonomous, event-driven hotel management agent built with Python and REST APIs, featuring room allocation, guest communication, housekeeping, repair scheduling, and emergency handling.

---

## Project Overview

`hotel-automation-agent` automates front-desk and operations workflows across a 20-room, 4-floor hotel against the Hotel v1 REST API:
- **Rooms:** Floors 1–4, units `x01`–`x05` per floor (`1`–`2` single, `3`–`4` double, `5` family).
- **Zero third-party dependencies:** Implemented strictly with the Python 3.10+ standard library.
- **Safety & Auditability:** Designed around priority queues, strict rate limiting, strict TLS verification, explicit handling of stale API reports, persistent state recovery, and operator overrides.

---

## Features

- **Room Allocation & Comment Interpretation (`analyze_booking`, `suitable`, `Hotel._choose_room`)**
  - Assigns arriving guests to clean, vacant, unblocked rooms while honoring room types (upgrades allowed, downgrades rejected) and enforcing Floor 1 for `step_free` or accessibility bookings.
  - Parses natural-language booking comments and pre-arrival guest messages for accessibility needs (`wheelchair`, stair difficulty), floor ranges (`"nothing above the second floor"`, `"floor 3 or higher"`), quiet preferences, and capacity upgrades (`crib`, `baby`, `"bigger bed than I booked"`, additional guests joining).
  - Preserves scarce Floor-1 and floor-constrained rooms for upcoming bookings when unconstrained guests arrive earlier.
  - Drops waiting guests once the 30-minute arrival waiting window expires so departed guests are not assigned rooms late.
  - Avoids unnecessary room moves for in-house guests outside forced emergency relocations.

- **Housekeeping Scheduling (`Hotel._process_cleaning`)**
  - Dispatches at most `2` concurrent cleaners (30 hotel minutes per clean, 4-hour SLA) and never cleans an occupied room.
  - Prioritizes urgent inspection-hold cleanings, dirty rooms matching waiting or soon-arriving guests (within 90 hotel minutes), Floor-1 demand, and oldest dirty timestamps.

- **Maintenance & Repairs (`Hotel._process_repairs`)**
  - Queues repairs automatically from maintenance reports and physical hazard safety messages, enforcing `1` concurrent repair technician (45 hotel minutes per repair, 2-hour SLA).
  - Prioritizes safety-urgent and occupied-room repairs while withholding rooms under active/pending repair from new assignments.

- **Guest Messaging & Escalation (`classify_detailed`, `map_to_allowed_topics`, `compose_reply`)**
  - Performs multi-topic, negation-aware classification with SLA sorting (30 hotel minutes for `safety`, 2 hotel hours for normal inquiries).
  - Strictly sends only the 8 API-supported `/reply` topics: `room_problem`, `noise`, `late_arrival`, `early_checkin`, `refund`, `lost_property`, `safety`, and `question`.
  - Escalates **only** `safety` and `refund` messages, and never promises refunds in reply text.

- **Emergency Notice Handling (`Hotel._handle_notice_event`, `Hotel._check_notice_deadlines`)**
  - Extracts affected rooms/floors, deadlines, and inspection hold durations (`deadline` + `"for N minutes/hours"` or number-word durations).
  - Automatically blocks affected rooms, queues emergency relocations from unsafe or inspection-held rooms, prioritizes pre-inspection cleaning, tracks hold expirations, and logs/alerts operators cleanly on unrecognized notices (`notice.txt` + terminal alerts).

- **Live Operator Controls**
  - Supports interactive stdin commands (`status`, `pause`, `resume`, `block`, `unblock`, `assign`, `clean`, `repair`, `reply`, `ack`, `help`) and file-based controls (`blocked_rooms.json`, `operator_commands.json`).

---

## System Architecture

Each loop iteration (`Hotel.tick`) follows an event-first, arrival-prioritized pipeline:

```text
GET /events (cursor paginated)  --> Event State Merge (book, overrides, wait, messages, notices)
                                          │
GET /rooms (on activity / cadence) -------┼--> Reconcile rooms & uncertain POST locks
                                          │
Decision Queues (strict SLA order):       │
  1. Safety messages (30m SLA) -----------┼--> POST /reply  (urgent safety + repair queueing)
  2. Waiting arrivals (30m SLA) ----------┼--> POST /assign (suitability + floor preservation)
  3. Notice relocations (deadline order) ─┼--> POST /assign
  4. Normal messages (2h SLA) ------------┼--> POST /reply
  5. Maintenance queue (max 1 active) ----┼--> POST /repair
  6. Housekeeping queue (max 2 active) ---┼--> POST /clean
                                          │
Idle End-of-Tick Housekeeping:            │
  - Non-blocking 1-page GET /bookings refresh (every 45m when queues are clear)
  - Periodic GET /status completion check & atomic hotel_state.json save
```

### Event-Driven Consistency Over Stale Reports
Because `GET /bookings` can trail live updates by up to one hotel hour, `hotel.py` treats `/events` (`booking.created`, `booking.changed`, `booking.cancelled`, `guest.arrived`, `guest.checked_out`, `message.received`, `cleaning.finished`, `repair.finished`, `notice`) as authoritative, merges booking updates into `overrides`, and ensures periodic paginated `/bookings` refreshes never overwrite newer event-driven patches or block waiting arrivals.

### State Persistence & Run Isolation
`StateStore` saves JSON state atomically (`hotel_state.json`) keyed by a one-way SHA-256 fingerprint of the API key (`api_key_fingerprint`, never writing raw keys to disk or logs). On completion (`finished` or HTTP `410`) or detection of a new run (`run_id` change, backward `hotel_time`, or changed `first_event_hash`), prior state is archived cleanly to prevent cross-run contamination.

---

## Technology Stack

- **Language:** Python 3.10+ (tested on Python 3.14)
- **Libraries:** Python Standard Library only (`http.client`, `urllib.request`, `ssl`, `json`, `re`, `dataclasses`, `threading`, `queue`, `logging`, `argparse`, `hashlib`, `unittest`)
- **Protocols:** HTTPS REST JSON API with persistent keep-alive support and strict TLS validation

---

## Installation and Execution Instructions

1. **Clone the repository:**
   ```bash
   git clone https://github.com/BHASKAR0111/hotel-automation-agent.git
   cd hotel-automation-agent
   ```

2. **Configure `HOTEL_API_KEY`** (see [API Configuration](#api-configuration-using-environment-variables)).

3. **Run the agent:**
   ```bash
   python hotel.py
   ```

### Optional CLI Arguments
- `--fresh`: Archive any existing `hotel_state.json` and start with clean state.
- `--state-file <path>`: Custom state JSON path (default: `hotel_state.json`).
- `--base-url <url>`: Override the Hotel API base URL.
- `--ca-file <path>`: Custom CA bundle (`.pem`) for TLS verification.
- `--no-interactive`: Disable the stdin interactive operator console.

---

## API Configuration Using Environment Variables

Never hardcode API keys or commit `.env` files to source control.

- **PowerShell:**
  ```powershell
  $env:HOTEL_API_KEY="your-api-key"
  python hotel.py --fresh
  ```
- **Bash / zsh:**
  ```bash
  export HOTEL_API_KEY="your-api-key"
  python hotel.py --fresh
  ```
- **Local `.env` file (gitignored):**
  ```env
  HOTEL_API_KEY=your-api-key
  ```
- **Interactive Prompt:** If `HOTEL_API_KEY` is unset, `prompt_api_key()` masks input with `*` in Win32 consoles or safely falls back when running under redirected stdin/PTY terminals.
- **TLS Security:** Strict verification (`ssl.CERT_REQUIRED`, `check_hostname=True`) is always enabled (`build_ssl_context()`). On Windows, expired root certificates in the OS store are filtered out from the trusted CA set without disabling verification.

---

## Error Handling and Rate Limiting

- **Strict 5 Requests/Second Limit:** `API._wait_rate_limit()` enforces a rolling 1.0-second cap (`MAX_REQUESTS_PER_SEC = 5`) and minimum spacing (`MIN_REQUEST_INTERVAL_SEC = 0.205`).
- **Connection Efficiency:** Live HTTPS requests reuse a persistent keep-alive `http.client.HTTPSConnection` while proactively refreshing sockets idle longer than `2.0` seconds before mutating `POST` requests to reduce stale-socket errors.
- **Idempotent `GET` Retries:** `/events`, `/rooms`, `/status`, and full `/bookings` refreshes retry transient HTTP `429`/`5xx`, timeouts, connection drops, and malformed JSON with bounded exponential backoff + jitter (`max_retries=3`). Background `refresh_bookings_step()` uses `max_retries=0` so `/bookings` `503`s yield without delaying arrivals.
- **Safe Non-Idempotent `POST` Reconciliation:**
  - Explicit pre-execution rejections (`502`, `503`, `504`, `429`) are marked `transient=True, uncertain=False`, reconciled on the next poll, and retried safely.
  - Mid-flight timeouts, socket drops, and `HTTP 500` responses are marked `uncertain=True` and tracked individually in `uncertain_actions` without interrupting unrelated guests/rooms.
  - `/assign` and `/clean` outcomes are reconciled directly against fresh `/rooms` snapshots; `/reply` and `/repair` do not assume undocumented server idempotency and avoid blind duplicate retries.
- **Fail-Fast Conditions:** `401`/`403` raise `APIAuthError`, certificate failures raise `APITLSError` on the first attempt, and `410` terminates the day cleanly as `APIDayFinishedError`.

---

## Automated Testing

Run the full test suite (`unittest`) using the local mocked HTTP handler and in-memory hotel simulation:

```bash
python -m unittest -v
```

The 26 automated tests in `test_hotel.py` cover:
- Time parsing and midnight wrap-around arithmetic
- Natural-language booking comment interpretation (accessibility, floor ranges, companion/bigger-bed upgrades, negations) and room suitability constraints
- Multi-topic guest message classification, policy compliance (never promising refunds, restricted escalation, API-allowed topics), and maintenance repair queuing
- Event pagination, restart recovery, run-isolation archiving, and stale `/bookings` override protection
- Sliding-window rate limiting (`<= 5 req/sec`), `GET` retry logic, strict TLS validation (`APITLSError`, `build_ssl_context`), `503` recovery vs mid-flight uncertain `POST` reconciliation
- Emergency inspection holds, evacuation relocations, unknown notice alerting, and simulated hotel-day SLA verification

All tests run offline against mocked API responses (`MockHotelServer` and custom HTTP openers). Live assessment scores depend on the live server environment and unseen scenarios.

---

## Known Limitations and Potential Improvements

- **Rule-Based NLP:** Comment and message interpretation (`analyze_booking`, `classify_detailed`) uses structured regex patterns rather than a statistical/LLM classifier, so highly unusual phrasing may fall back to `question` or require manual intervention.
- **Unrecognized Emergency Notices:** Recognized scenarios (room blocks, inspection holds, evacuations, cleaner/repair capacity changes, restorations) are handled automatically, while unrecognized notice formats raise urgent alerts in `notice.txt` and the console for operator action rather than guessing automatically. Not all possible emergency scenarios can be guaranteed without prior notice structure examples.
- **Non-Idempotent Uncertain Writes:** Because `/reply` and `/repair` provide no server lookup endpoint to verify whether a mid-flight timed-out `POST` executed, those specific tasks enter `uncertain_hold` (for `/reply`) or hold for the repair window (for `/repair`) rather than risking duplicate replies or repairs.
- **Live Server Visibility:** During a run, the `/bookings` list itself can lag real-time state; reliance on live events works cleanly as long as `/events` remains ordered and complete.
- **Future Enhancements:** Adding optional structured LLM/classifier fallback under strict latency budgets, richer outbound FAQ templates for hotel-specific hours/policies, and automated end-of-day telemetry reports.
