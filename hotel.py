"""Autonomous hotel management agent.

Standard-library-only automation for managing check-ins, room allocation,
housekeeping, maintenance repairs, guest communications, and emergency notices
against the Hotel v1 REST API.
"""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import asdict, dataclass, field
from datetime import datetime
import getpass
import hashlib
import http.client
import io
import json
import logging
import os
import queue
import random
import re
import ssl
import sys
import threading
import time
from typing import Any
from urllib.error import HTTPError, URLError
from urllib.parse import urlsplit
from urllib.request import Request, urlopen
import warnings

BASE_URL = 'https://ai-interview.azzurrohotels.com:3007/api/hotel/v1'

ROOM_RANK: dict[str, int] = {'single': 1, 'double': 2, 'family': 3}
RANK_TO_TYPE: dict[int, str] = {1: 'single', 2: 'double', 3: 'family'}

# Strictly allowed topics for POST /reply per API specification
ALLOWED_REPLY_TOPICS: tuple[str, ...] = (
    'room_problem',
    'noise',
    'late_arrival',
    'early_checkin',
    'refund',
    'lost_property',
    'safety',
    'question',
)
ALLOWED_REPLY_TOPICS_SET: frozenset[str] = frozenset(ALLOWED_REPLY_TOPICS)
INTERNAL_TO_ALLOWED_TOPIC: dict[str, str] = {
    'room_problem': 'room_problem',
    'noise': 'noise',
    'late_arrival': 'late_arrival',
    'early_checkin': 'early_checkin',
    'refund': 'refund',
    'lost_property': 'lost_property',
    'safety': 'safety',
    'question': 'question',
    # Unsupported internal classifications mapped to allowed API topics
    'accessibility': 'question',
    'room_upgrade_request': 'question',
    'housekeeping': 'question',
    'late_checkout': 'question',
    'booking_change': 'question',
    'amenities': 'question',
}

# Operational SLAs and constraints (all durations in hotel minutes)
ARRIVAL_SLA_MIN = 30
CLEAN_DURATION_MIN = 30
CLEAN_SLA_MIN = 240
DEFAULT_MAX_CLEANERS = 2
REPAIR_DURATION_MIN = 45
REPAIR_SLA_MIN = 120
DEFAULT_MAX_REPAIRERS = 1
MSG_NORMAL_SLA_MIN = 120
MSG_SAFETY_SLA_MIN = 30

# Strict rate limit: never exceed 5 requests per 1.0 second
MAX_REQUESTS_PER_SEC = 5
MIN_REQUEST_INTERVAL_SEC = 0.205
REQUEST_TIMEOUT_SEC = 8.0
MAX_EVENT_PAGES_PER_TICK = 100
MAX_BOOKING_PAGES_PER_REFRESH = 25
BOOKINGS_REFRESH_INTERVAL_HOTEL_MIN = 45
STATUS_POLL_INTERVAL_TICKS = 5

DEFAULT_STATE_FILE = 'hotel_state.json'
DEFAULT_BLOCKED_FILE = 'blocked_rooms.json'
DEFAULT_NOTICE_FILE = 'notice.txt'
DEFAULT_COMMANDS_FILE = 'operator_commands.json'
DEFAULT_LOG_FILE = 'hotel.log'


# ---------------------------------------------------------------------------
# Time & Logging Helpers
# ---------------------------------------------------------------------------

def parse_minutes(value: Any) -> int | None:
    """Parse a hotel time string ('06:30', '1:45pm', '2026-12-10T06:30:00Z') to minutes since 00:00."""
    if value is None or isinstance(value, bool):
        return None
    if isinstance(value, (int, float)):
        return int(value) % 1440
    text = str(value).strip()
    if not text:
        return None
    match = re.search(r'(?:^|\D)(\d{1,2}):(\d{2})(?::\d{2})?\s*(am|pm)?\b', text, re.IGNORECASE)
    if not match:
        return None
    hours, mins = int(match.group(1)), int(match.group(2))
    ampm = (match.group(3) or '').lower()
    if ampm:
        if hours < 1 or hours > 12 or mins < 0 or mins > 59:
            return None
        if ampm == 'pm' and hours != 12:
            hours += 12
        elif ampm == 'am' and hours == 12:
            hours = 0
        return hours * 60 + mins
    if hours == 24 and mins == 0:
        return 0
    if 0 <= hours <= 23 and 0 <= mins <= 59:
        return hours * 60 + mins
    return None


def minutes(value: Any) -> int:
    """Backwards-compatible time parser returning 0 when unparseable."""
    parsed = parse_minutes(value)
    return 0 if parsed is None else parsed


def format_hotel_time(mins: int | None) -> str:
    """Format hotel minutes as HH:MM."""
    if mins is None:
        return '--:--'
    norm = mins % 1440
    return f'{norm // 60:02d}:{norm % 60:02d}'


def elapsed_minutes(start: int, now: int) -> int:
    """Compute elapsed hotel minutes from start to now, handling midnight wrap-around."""
    delta = (now % 1440) - (start % 1440)
    if delta < 0:
        delta += 1440
    return delta


def remaining_minutes(start: int, now: int, sla: int) -> int:
    """Compute remaining SLA minutes (negative if overdue)."""
    return sla - elapsed_minutes(start, now)


def add_hotel_minutes(start: int, delta: int) -> int:
    """Add delta minutes to a hotel minute timestamp modulo 24h."""
    return (start + delta) % 1440


class HotelClock:
    """Shared mutable hotel clock used to enrich all log records with [HH:MM]."""

    def __init__(self) -> None:
        self.now: int | None = None


class HotelLogFilter(logging.Filter):
    """Injects formatted hotel time and masks bearer tokens in log messages."""

    _BEARER_RE = re.compile(r'(Bearer\s+)[A-Za-z0-9._\-+/=]+', re.IGNORECASE)

    def __init__(self, clock: HotelClock) -> None:
        super().__init__()
        self.clock = clock

    def filter(self, record: logging.LogRecord) -> bool:
        record.hotel_time = format_hotel_time(self.clock.now)
        if isinstance(record.msg, str):
            record.msg = self._BEARER_RE.sub(r'\1***', record.msg)
        return True


def configure_logging(clock: HotelClock, log_file: str = DEFAULT_LOG_FILE) -> logging.Logger:
    """Configure console and file logging with hotel time context."""
    logger = logging.getLogger('hotel_agent')
    logger.setLevel(logging.INFO)
    logger.handlers.clear()
    logger.propagate = False

    formatter = logging.Formatter(
        '%(asctime)s [Hotel %(hotel_time)s] %(levelname)-7s %(message)s',
        datefmt='%H:%M:%S',
    )
    flt = HotelLogFilter(clock)

    stream_handler = logging.StreamHandler()
    stream_handler.setFormatter(formatter)
    stream_handler.addFilter(flt)
    logger.addHandler(stream_handler)

    if log_file:
        file_handler = logging.FileHandler(log_file, encoding='utf-8')
        file_handler.setFormatter(formatter)
        file_handler.addFilter(flt)
        logger.addHandler(file_handler)

    return logger


def load_dotenv(path: str = '.env') -> None:
    """Load key=value pairs from .env without overriding existing environment variables."""
    if not os.path.exists(path):
        return
    try:
        with open(path, 'r', encoding='utf-8') as f:
            for raw_line in f:
                line = raw_line.strip()
                if not line or line.startswith('#') or '=' not in line:
                    continue
                key, val = line.split('=', 1)
                key = key.strip()
                val = val.strip().strip('"').strip("'")
                if key and key not in os.environ:
                    os.environ[key] = val
    except OSError:
        pass


# ---------------------------------------------------------------------------
# Natural-Language Comment & Message Interpretation
# ---------------------------------------------------------------------------

_FLOOR_WORDS: list[tuple[int, str]] = [
    (1, r'(?:ground|first|1st)\s+floor|(?:floor|level)\s*1\b'),
    (2, r'(?:second|2nd)\s+floor|(?:floor|level)\s*2\b'),
    (3, r'(?:third|3rd)\s+floor|(?:floor|level)\s*3\b'),
    (4, r'(?:fourth|4th)\s+floor|(?:floor|level)\s*4\b'),
]

_NEGATION_PREFIX = r'(?:not|no|avoid|never|without|don.?t\s+(?:want|put|assign)|except)\s+(?:on\s+|a\s+|the\s+)?'


@dataclass
class CommentRequirements:
    """Structured constraints and soft preferences extracted from a booking."""

    step_free: bool = False
    min_rank: int = 1
    required_floor: int | None = None
    excluded_floors: set[int] = field(default_factory=set)
    preferred_floors: list[int] = field(default_factory=list)
    preferred_room: str | None = None
    prefer_quiet: bool = False
    notes: list[str] = field(default_factory=list)


def analyze_booking(booking: dict[str, Any]) -> CommentRequirements:
    """Interpret booking fields and natural-language comment into structured requirements."""
    req = CommentRequirements()
    booked_rank = ROOM_RANK.get(str(booking.get('room_type') or '').lower(), 1)
    req.min_rank = booked_rank
    if booking.get('step_free'):
        req.step_free = True
        req.required_floor = 1

    raw_comment = str(booking.get('comment') or '').strip()
    if not raw_comment:
        return req

    t = raw_comment.lower()

    # Accessibility / step-free indicators
    step_free_pat = (
        r'\b(?:wheelchair|step[- ]?free|no stairs|unable to climb stairs|'
        r'cannot (?:use|climb|manage|do) stairs|can.?t (?:use|climb|manage|do) stairs|'
        r'struggl\w* with stairs|trouble with stairs|difficult\w* with stairs|'
        r'mobility|accessible room|disabled access|crutches|walker|walking frame|cane|'
        r'bad knees?|knee surgery|hip surgery|elderly|avoid stairs|'
        r'need(?:s)? (?:an? )?(?:elevator|lift))\b'
    )
    if re.search(step_free_pat, t) and not re.search(r'\bno\s+wheelchair\b|\bnot\s+step[- ]?free\b', t):
        req.step_free = True
        req.required_floor = 1

    # Floor range constraints & explicit floor requests (respecting negations and ranges)
    for floor_num, floor_pat in _FLOOR_WORDS:
        neg_pat = _NEGATION_PREFIX + r'(?:' + floor_pat + r')'
        if re.search(neg_pat, t):
            if not req.step_free or floor_num != 1:
                req.excluded_floors.add(floor_num)
            continue

        upper_bound_pat = (
            r'(?:nothing\s+(?:above|higher\s+than)|no\s+higher\s+than|at\s+most|max(?:imum)?(?:\s+of)?|'
            r'not\s+above|below|under|on\s+or\s+below)\s+(?:the\s+)?(?:' + floor_pat + r')'
            r'|(?:' + floor_pat + r')\s+or\s+(?:lower|below)'
        )
        lower_bound_pat = (
            r'(?:' + floor_pat + r')\s+or\s+(?:higher|above)'
            r'|(?:at\s+least|nothing\s+below|on\s+or\s+above)\s+(?:the\s+)?(?:' + floor_pat + r')'
        )
        strict_above_pat = r'\babove\s+(?:the\s+)?(?:' + floor_pat + r')'

        if re.search(upper_bound_pat, t):
            for f in (1, 2, 3, 4):
                if f > floor_num:
                    req.excluded_floors.add(f)
            continue
        if re.search(lower_bound_pat, t):
            for f in (1, 2, 3, 4):
                if f < floor_num:
                    req.excluded_floors.add(f)
            continue
        if re.search(strict_above_pat, t) and not re.search(r'\bnothing\s+above\b', t):
            for f in (1, 2, 3, 4):
                if f <= floor_num:
                    req.excluded_floors.add(f)
            continue

        if re.search(r'(?:' + floor_pat + r')', t):
            if floor_num == 1 and re.search(r'\b(?:prefer|ideally|if possible)\b', t) and not req.step_free:
                if 1 not in req.preferred_floors:
                    req.preferred_floors.append(1)
            else:
                req.required_floor = floor_num

    # Top / highest floor
    if re.search(r'\b(?:highest|top|uppermost)\s+floor\b', t):
        if not req.step_free:
            req.required_floor = 4
        else:
            req.notes.append('Requested top floor conflicts with step_free; floor 1 enforced')

    # Soft high/low floor preferences
    if re.search(r'\b(?:high|upper|higher)\s+floor\b', t) and req.required_floor is None and not req.excluded_floors:
        req.preferred_floors.extend([4, 3])
    if re.search(r'\b(?:low|lower)\s+floor\b', t) and req.required_floor is None and not req.excluded_floors:
        req.preferred_floors.extend([2, 1] if not req.step_free else [1])

    # Semantic room size, additional guest, bigger bed, and family requirements
    negated_upgrade = bool(
        re.search(r'\b(?:just\s+me|only\s+one\s+person|traveling\s+alone|don.?t\s+need\s+a\s+bigger|no\s+upgrade)\b', t)
    )
    if not negated_upgrade:
        family_pat = (
            r'\b(?:family\s+(?:room|suite)|crib|cot|baby\s+bed|toddler|infant|baby|'
            r'extra\s+bed|rollaway|sofa\s+bed|with\s+(?:kids|children)|'
            r'(?:3|4|5|three|four|five)\s+(?:guests|people|adults|persons|of\s+us)|'
            r'family\s+of\s+(?:3|4|5)|(?:two|2)\s+(?:friends|guests|people|adults)\s+(?:are\s+)?joining|'
            r'bigger\s+than\s+(?:a\s+)?double|largest\s+room)\b'
        )
        double_or_bigger_pat = (
            r'\b(?:double\s+room|double\s+bed|queen\s+bed|king\s+bed|full[- ]?size\s+bed|'
            r'(?:bigger|larger|wider)\s+(?:bed|room)|bed\s+(?:big\s+enough\s+)?for\s+two|'
            r'(?:two|2|twin|separate)\s+beds|couple|'
            r'(?:2|two)\s+(?:guests|people|adults|persons|of\s+us)|sharing\s+(?:the\s+|a\s+)?(?:room|bed)|plus\s+one|'
            r'joining\s+(?:me|us)|coming\s+with\s+me|staying\s+with\s+me)\b'
            r'|\b(?:sister|brother|partner|wife|husband|spouse|friend|colleague|mom|mother|dad|father|'
            r'daughter|son|cousin|relative|companion|another\s+(?:person|adult|guest))\b.*\b(?:joining|coming|staying|sharing)\b'
            r'|\b(?:need|want|require)\s+(?:an?\s+)?upgrade\b|\bmore\s+space\s+than\s+i\s+booked\b'
        )
        if re.search(family_pat, t):
            req.min_rank = max(req.min_rank, ROOM_RANK['family'])
            req.notes.append('family/capacity requirement from comment')
        elif re.search(double_or_bigger_pat, t):
            # If booked single -> at least double; if booked double and asking for bigger room/bed than booked -> family
            if re.search(r'\b(?:bigger|larger)\s+(?:bed|room)\s+than\s+(?:i\s+)?booked\b|\bmore\s+space\s+than\s+(?:i\s+)?booked\b', t) and booked_rank >= 2:
                req.min_rank = max(req.min_rank, ROOM_RANK['family'])
                req.notes.append('room upgrade requested beyond booked double')
            else:
                req.min_rank = max(req.min_rank, ROOM_RANK['double'])
                req.notes.append('double/companion requirement from comment')

    # Specific room number preference (e.g., "room 203")
    room_match = re.search(r'\broom\s*#?\s*([1-4]0[1-5])\b', t)
    if room_match:
        req.preferred_room = room_match.group(1)

    # Quiet / noise-sensitive preference
    if re.search(r'\b(?:quiet|light sleeper|away from (?:street|elevator|lift|stairs|noise)|peaceful|noise keeps me awake)\b', t):
        req.prefer_quiet = True
        if req.required_floor is None and not req.preferred_floors:
            high_opts = [f for f in (4, 3) if f not in req.excluded_floors]
            if high_opts:
                req.preferred_floors.extend(high_opts)

    # Operational informational notes
    if re.search(r'\bearly check[- ]?in|arriv\w*\s+early\b', t):
        req.notes.append('early check-in noted')
    if re.search(r'\blate arrival|arriv\w*\s+late|late check[- ]?in\b', t):
        req.notes.append('late arrival noted')
    if re.search(r'\ballerg|pet|dog|cat|honeymoon|anniversary|birthday\b', t):
        req.notes.append('special guest note')

    # Enforce hard invariant: step-free always stays on floor 1
    if req.step_free:
        req.required_floor = 1
        req.excluded_floors.discard(1)

    return req


def infer_room_type(room: dict[str, Any]) -> str:
    """Return room type from room payload, falling back to room numbering rule (1-2 single, 3-4 double, 5 family)."""
    rtype = str(room.get('type') or '').lower()
    if rtype in ROOM_RANK:
        return rtype
    num_str = str(room.get('room') or '')
    if num_str.isdigit():
        last = int(num_str) % 10
        if last in (1, 2):
            return 'single'
        if last in (3, 4):
            return 'double'
        if last == 5:
            return 'family'
    return ''


def infer_room_floor(room: dict[str, Any]) -> int:
    """Return floor number from room payload, falling back to hundreds digit."""
    if room.get('floor') is not None:
        return int(room['floor'])
    num_str = str(room.get('room') or '')
    if num_str.isdigit() and len(num_str) >= 3:
        return int(num_str[0])
    return 0


def suitable(
    booking: dict[str, Any],
    room: dict[str, Any],
    blocked_rooms: set[str] | None = None,
    unavailable_rooms: set[str] | None = None,
) -> bool:
    """Return True if room satisfies all hard booking, accessibility, and availability constraints."""
    room_id = str(room.get('room') or '')
    if not room_id:
        return False
    if blocked_rooms and room_id in blocked_rooms:
        return False
    if unavailable_rooms and room_id in unavailable_rooms:
        return False
    if room.get('occupied_by') or not room.get('clean') or room.get('cleaner_inside'):
        return False

    rtype = infer_room_type(room)
    room_rank = ROOM_RANK.get(rtype, 0)
    if room_rank == 0:
        return False

    req = analyze_booking(booking)
    raw_rtype = str(booking.get('room_type') or '').lower()
    if raw_rtype not in ROOM_RANK:
        return False
    if room_rank < req.min_rank:
        return False

    floor = infer_room_floor(room)
    if req.step_free and floor != 1:
        return False
    if req.required_floor is not None and floor != req.required_floor:
        return False
    if floor in req.excluded_floors:
        return False

    return True


# Message topic classification & replies
_TOPIC_PATTERNS: list[tuple[str, str, str | None]] = [
    (
        'safety',
        r'\b(?:fire|smoke|sparks?|sparking|short[- ]?circuit|electric\s*shock|electrocute|injur\w*|danger\w*|unsafe|'
        r'don.?t\s+feel\s+safe|feel\s+unsafe|suspicious\s+person|fumes|toxic|'
        r'(?:gas|smoke|burning|chemical)\s*(?:smell|odor|leak)|'
        r'smell\w*\s+(?:of\s+|like\s+)?(?:gas|smoke|burning|chemicals?)|'
        r'flood\w*|slip\w*|tripped\s+(?:on|over)|trip\s+hazard|fell\s+(?:down|over|on|in|off)|fall(?:ing)?\s+(?:down|hazard)|'
        r'blood|bleeding|exposed\s*wir\w*|hurt|medical|ambulance|doctor|faint\w*|dizzy|chest\s+pain|unconscious|allergic\s+reaction|choking|'
        r'emergency|carbon\s*monoxide|smoke\s+(?:detector|alarm)|alarm\s*(?:going|ringing|beeping)|'
        r'broken\s*glass|shattered|ceiling\s+collaps\w*|intruder|trapped|locked\s+(?:in|inside)|stuck\s+in\s+(?:the\s+)?(?:elevator|lift|room|bathroom))\b',
        None,
    ),
    (
        'refund',
        r'\b(?:refund\w*|money\s*back|reimburse\w*|compensation|compensate|chargeback|'
        r'(?:partial|full)\s*refund|waive\s*(?:the\s*)?fee|overcharg\w*|charged\s+twice|double\s+charge\w*|billing\s*(?:error|dispute|adjustment)|'
        r'price\s+reduction|discount|money\s+adjusted|credit\s+(?:my|the)\s+(?:card|account)|'
        r'reduce\s+(?:the\s+)?(?:bill|rate|price|charge)|take\s+(?:something\s+|it\s+)?off\s+(?:the\s+|our\s+|my\s+)?bill|'
        r'shouldn.?t\s+have\s+to\s+pay|(?:complimentary|free)\s+night)\b',
        r'\b(?:no|not\s+asking\s+for|don.?t\s+(?:want|need))\s+(?:a\s+)?refund\b',
    ),
    (
        'room_problem',
        r'\b(?:broken|not\s+working|doesn.?t\s+work|don.?t\s+work|isn.?t\s+working|aren.?t\s+working|'
        r'stopped\s+working|quit\s+working|no\s+longer\s+working|ceased\s+working|malfunction\w*|defective|out\s+of\s+order|damaged|unusable|'
        r'won.?t\s+(?:turn(?:\s+(?:on|off))?|shut\s+off|work|open|close|shut|flush|drain|lock|unlock|latch|heat|cool)|'
        r'(?:can.?t|cannot|unable\s+to)\s+(?:turn\s+(?:on|off)|open|close|shut|lock|unlock|flush|adjust|get\s+(?:hot\s+water|the\s+\w+\s+to\s+work))|'
        r'(?:problem|issue|trouble|wrong)\s+with\s+(?:the\s+|our\s+|my\s+)?(?:room|ac|a/?c|air\s*con\w*|heat\w*|radiator|thermostat|water|hot\s+water|shower|toilet|sink|tap|faucet|drain|pipe|bath|tub|door|lock|key\s*card|window|blind|curtain|light|lamp|bulb|switch|outlet|socket|power|electricity|tv|television|remote|wi-?fi|internet|phone|safe|fridge|kettle|hairdryer|iron|fan|bed|mattress|chair|desk)|'
        r'leak\w*|dripping|clog\w*|blocked\s*(?:drain|toilet|sink|pipe)|draining\s+slowly|overflow\w*|puddle|wet\s+floor|water\s+(?:pouring|everywhere|on\s+the\s+floor)|'
        r'no\s+hot\s+water|water\s+is\s+cold|lukewarm|no\s+water|low\s+water\s+pressure|'
        r'fault\w*|repair|fix|air\s*condition\w*|\ba/?c\b\s*(?:broken|not|dead|isn.?t)|not\s+cooling|overheat\w*|'
        r'no\s+heating|heater\s+(?:broken|cold|not|isn.?t)|radiator|thermostat|freezing|(?:room|it)\s+(?:is\s+)?(?:too\s+cold|too\s+hot|boiling|stuffy)|'
        r'shower\s+(?:broken|cold|not|isn.?t)|tap\s+(?:broken|dripping|leaking)|faucet|sink\s+(?:broken|clog|leak)|'
        r'toilet\s+(?:broken|clog|won.?t|running)|lock\s+(?:broken|jammed|stuck)|key\s*card\s+(?:not|isn.?t|won.?t)|'
        r'door\s*(?:handle|knob|lock|latch|hinge)\s+(?:broken|loose|jammed|stuck|came\s+off|fell\s+off)|came\s+off|fell\s+off|hanging\s+off|stuck\s+(?:open|closed|shut|on)|'
        r'window\s+(?:broken|stuck|won.?t)|blind\w*\s+(?:broken|stuck)|curtain\s+fell|broken\s*glass|shattered|cracked\s*(?:window|mirror|glass|tile|sink|toilet)|'
        r'sparks?|sparking|short[- ]?circuit|exposed\s*wir\w*|frayed\s*(?:cord|wire)|flickering|buzzing|tripped|blown\s*(?:fuse|bulb)|'
        r'(?:smoke|fire|carbon\s*monoxide|co)\s*(?:alarm|detector)|alarm\s*(?:going|ringing|beeping|chirping)|locked\s+inside|trapped\s+in\s+(?:the\s+)?(?:room|bathroom)|'
        r'(?:gas|smoke|burning|electrical|chemical)\s*(?:smell|odor|leak)|smell\w*\s+(?:bad|terrible|horrible|awful|weird|foul|damp|musty|of\s+gas|like\s+gas|of\s+smoke|like\s+smoke|like\s+sewage)|stinks?|'
        r'light\s+(?:out|flickering|broken)|bulb\s+out|outlet\s+(?:broken|loose|dead)|socket\s+(?:broken|loose|dead)|'
        r'(?:no|lost)\s+(?:power|electricity|wi-?fi)|power\s+(?:out|isn.?t|off|down)|tv\s+(?:broken|not|no\s+signal)|wi-?fi\s+(?:not\s+working|down|broken)|'
        r'loose\s*(?:railing|handrail|tile|step|floorboard|fixture)|mold|mildew|musty|cockroach|bugs?|ants?|mice|pest)\b',
        r'\b(?:no\s+(?:problem|issue|leak)|not\s+broken|nothing\s+(?:is\s+)?broken|working\s+fine)\b',
    ),
    (
        'housekeeping',
        r'\b(?:dirty|unclean|not\s+clean|stained|messy|trash|rubbish|garbage|dusty|crumbs|'
        r'need\s+(?:fresh\s+)?towels|extra\s+towels|missing\s+towels|clean\s+sheets|'
        r'housekeeping|make\s+up\s+(?:the\s+)?room|soap|shampoo|toilet\s+paper|pillows?|blankets?)\b',
        None,
    ),
    (
        'noise',
        r'\b(?:noise|noisy|too\s+noisy|loud|music|party|shouting|yelling|screaming|arguing|banging|stomping|slamming|'
        r'footsteps|thumping|drilling|hammering|renovation|traffic|sirens|tv\s+blaring|talking\s+loudly|hear\s+everything|'
        r'woke\s+(?:me|us)\s+up|trouble\s+sleeping|hard\s+to\s+sleep|peace\s+and\s+quiet|'
        r'barking|construction|disturb\w*|can.?t\s+sleep|cannot\s+sleep|keeping\s+(?:me|us)\s+awake|thin\s+walls|racket)\b',
        r'\b(?:no\s+noise|not\s+noisy|very\s+quiet)\b',
    ),
    (
        'late_arrival',
        r'\b(?:late\s+arrival|arriv\w*\s+late\w*|later\s+than\s+(?:expected|planned)|late\s+check[- ]?in|check[- ]?in\s+late|running\s+late|'
        r'flight\s+(?:is\s+)?delayed|train\s+(?:is\s+)?delayed|missed\s+(?:our|my)\s+(?:flight|train|connection)|stuck\s+in\s+traffic|'
        r'won.?t\s+(?:arrive|get\s+there|make\s+it)\s+until|get\s+there\s+around|arrive\s+after|after\s+midnight|past\s+midnight|after\s+hours|'
        r'hold\s+(?:our|my)\s+room|arriving\s+(?:late\s+)?tonight)\b',
        None,
    ),
    (
        'early_checkin',
        r'\b(?:early\s+check[- ]?in|earlier\s+check[- ]?in|check[- ]?in\s+early|check[- ]?in\s+earlier|arriv\w*\s+earl\w*|here\s+early|'
        r'ahead\s+of\s+schedule|morning\s+arrival|get\s+(?:into\s+|in\s+)?(?:the\s+|our\s+|my\s+)?room\s+(?:early|earlier|before)|'
        r'ready\s+(?:early|earlier|before)|drop\s+(?:off\s+)?(?:our\s+|my\s+)?(?:bags|luggage|suitcases)\s+(?:early|before)|'
        r'store\s+(?:our\s+|my\s+)?(?:bags|luggage|suitcases)\s+(?:early|before|until))\b',
        None,
    ),
    (
        'late_checkout',
        r'\b(?:late\s+check[- ]?out|later\s+check[- ]?out|check[- ]?out\s+late\w*|stay\s+(?:a\s+bit\s+)?longer|'
        r'extend\s+check[- ]?out|leave\s+(?:a\s+bit\s+|a\s+little\s+)?later|keep\s+(?:the\s+|our\s+)?room\s+(?:longer|until|after))\b',
        None,
    ),
    (
        'lost_property',
        r'\b(?:lost|left\s+behind|forgot|forgotten|missing\s+(?:item|my)|misplaced|dropped\s+my|left\s+(?:my|our)\s+\w+|'
        r'can.?t\s+(?:find|locate)\s+my|cannot\s+(?:find|locate)\s+my|think\s+i\s+left|did\s+(?:anyone|housekeeping|staff|someone)\s+find|'
        r'handed\s+in|turned\s+in|still\s+in\s+(?:the\s+)?room)\b',
        None,
    ),
    (
        'accessibility',
        r'\b(?:wheelchair|step[- ]?free|no\s+stairs|ground\s+floor|first\s+floor|1st\s+floor|mobility|accessible|crutches|walker)\b',
        r'\b(?:no\s+wheelchair|not\s+step[- ]?free)\b',
    ),
    (
        'room_upgrade_request',
        r'\b(?:bigger\s+(?:bed|room)|larger\s+(?:bed|room)|double\s+bed|queen\s+bed|king\s+bed|extra\s+bed|crib|cot|'
        r'(?:sister|brother|partner|wife|husband|friend|guest)\s+(?:is\s+)?joining)\b',
        None,
    ),
    (
        'booking_change',
        r'\b(?:cancel\s+(?:my\s+|our\s+)?(?:booking|reservation)|extend\s+(?:my\s+|our\s+)?stay|shorten\s+(?:my\s+|our\s+)?stay|'
        r'add\s+(?:a|another|an\s+extra)\s+night|stay\s+(?:an\s+)?extra\s+night|change\s+(?:my\s+|our\s+)?(?:room|dates?|reservation)|'
        r'switch\s+rooms?|move\s+(?:to\s+(?:another|a\s+(?:quieter|different|higher|lower))|rooms?)|quieter\s+room|different\s+room|upgrade)\b',
        None,
    ),
    (
        'amenities',
        r'\b(?:wi-?fi|internet|password|breakfast|parking|garage|check[- ]?out\s+time|check[- ]?in\s+time|'
        r'reception|front\s+desk|luggage|elevator|lift|directions?|taxi|shuttle|airport|station|train|bus|'
        r'gym|fitness|pool|swimming|spa|restaurant|bar|laundry|pet|pets|dog|cat|balcony|view|smoking|room\s+service|'
        r'towel|blanket|pillow|iron|hairdryer|kettle|fridge|mini[- ]?bar|safe|adapter)\b',
        None,
    ),
]

_TOPIC_PHRASES: dict[str, str] = {
    'safety': (
        'Please avoid the hazard and move to a safe area immediately if necessary. '
        'We are escalating this urgently to hotel management. '
        'Contact emergency services if there is immediate danger.'
    ),
    'refund': (
        'Your refund or compensation request has been escalated to the hotel manager for review; '
        'only the manager can review and decide on refunds.'
    ),
    'room_problem': (
        'We are sorry about the issue in your room. '
        'We have logged a maintenance repair request and will address it as soon as possible.'
    ),
    'housekeeping': (
        'We apologize for the housekeeping issue and have notified our housekeeping team to assist promptly.'
    ),
    'accessibility': (
        'Thank you for letting us know about your accessibility requirements; '
        'we have noted step-free ground-floor access on your booking.'
    ),
    'room_upgrade_request': (
        'Thank you for letting us know about your updated room and bed requirements; '
        'we have updated your booking notes so a suitable room is arranged.'
    ),
    'noise': 'We are sorry about the noise disturbance and will look into it promptly.',
    'late_arrival': 'Thank you for letting us know about your late arrival; we have noted this on your booking.',
    'early_checkin': 'We will check whether a clean, suitable room is available for early check-in upon your arrival.',
    'late_checkout': 'Thank you for asking about a late check-out; our team will review availability for your departure.',
    'lost_property': (
        'We will check our lost property log right away. '
        'Please share any identifying details and where the item may have been left.'
    ),
    'booking_change': 'We have noted your booking or room change request and will review available options for you.',
    'amenities': 'Thank you for reaching out; our front desk team has noted your inquiry and will share the details shortly.',
    'question': 'Thank you for contacting us. We will assist with your request.',
}

ESCALATE_TOPICS = frozenset({'safety', 'refund'})


def classify_detailed(text: str) -> list[str]:
    """Identify all applicable internal topics in a guest message."""
    t = str(text or '').lower()
    topics: list[str] = []
    for topic, pattern, negation in _TOPIC_PATTERNS:
        candidate_text = re.sub(negation, ' ', t) if negation else t
        if re.search(pattern, candidate_text):
            topics.append(topic)

    has_question_syntax = '?' in t or bool(
        re.search(
            r'\b(?:what\s+time|what\s+(?:is|are)|when\s+(?:is|are|does|do)|where\s+(?:is|are)|'
            r'how\s+(?:do|can|to)|can\s+(?:i|we|you)|could\s+(?:i|we|you)|is\s+there|are\s+there|do\s+you\s+(?:have|offer))\b',
            t,
        )
    )
    if not topics or (has_question_syntax and 'question' not in topics):
        topics.append('question')
    return topics


def map_to_allowed_topics(internal_topics: list[str]) -> list[str]:
    """Map internal classifications strictly to the eight API-allowed /reply topics."""
    mapped: list[str] = []
    seen: set[str] = set()
    for topic in internal_topics:
        allowed = INTERNAL_TO_ALLOWED_TOPIC.get(topic, 'question')
        if allowed in ALLOWED_REPLY_TOPICS_SET and allowed not in seen:
            seen.add(allowed)
            mapped.append(allowed)
    return mapped or ['question']


def classify(text: str) -> list[str]:
    """Identify all applicable API-allowed topics in a guest message."""
    return map_to_allowed_topics(classify_detailed(text))


def reply(topics: list[str]) -> str:
    """Build a multi-topic response adhering strictly to hotel policy (never promise refunds)."""
    seen: set[str] = set()
    parts: list[str] = []
    specific = [x for x in topics if x != 'question' and x in _TOPIC_PHRASES]
    chosen = specific if specific else topics
    ordered = sorted(chosen, key=lambda x: (0 if x == 'safety' else 1))
    for topic in ordered:
        if topic in seen:
            continue
        seen.add(topic)
        phrase = _TOPIC_PHRASES.get(topic)
        if phrase:
            parts.append(phrase)
    return ' '.join(parts) if parts else _TOPIC_PHRASES['question']


def compose_reply(
    internal_topics: list[str],
    text: str,
    booking: dict[str, Any] | None = None,
    room: str | None = None,
) -> str:
    """Build a context-aware multi-topic reply tailored to the guest's message and booking context."""
    t = str(text or '').lower()
    base_parts: list[str] = []
    seen: set[str] = set()
    specific = [x for x in internal_topics if x != 'question' and x in _TOPIC_PHRASES]
    chosen = specific if specific else internal_topics
    ordered = sorted(chosen, key=lambda x: (0 if x == 'safety' else 1))

    for topic in ordered:
        if topic in seen:
            continue
        seen.add(topic)
        if topic == 'room_problem':
            room_note = f' for room {room}' if room else ''
            if re.search(r'\b(?:hot water|water|leak|drip|clog|drain|sink|shower|toilet|tap|faucet|pipe|puddle|bath|tub)\b', t):
                base_parts.append(
                    f'We are sorry about the plumbing/water issue{room_note}. '
                    'We have dispatched our maintenance team to inspect and repair it as soon as possible.'
                )
            elif re.search(r'\b(?:heat|heater|radiator|cold|freezing|thermostat|air\s*condition|ac|a/c|cooling|hot|stuffy)\b', t):
                base_parts.append(
                    f'We are sorry about the heating/cooling issue{room_note}. '
                    'We have logged a maintenance repair request and will address it promptly.'
                )
            elif re.search(r'\b(?:lock|key\s*card|door|window|blind|curtain|handle|knob|latch|hinge|glass)\b', t):
                base_parts.append(
                    f'We are sorry about the door/window hardware issue{room_note}. '
                    'We have queued a maintenance repair and will resolve it promptly.'
                )
            elif re.search(r'\b(?:spark|wire|alarm|detector|fuse|breaker|light|lamp|bulb|outlet|socket|power|electricity|tv|television|remote|wi-?fi|internet)\b', t):
                base_parts.append(
                    f'We are sorry about the electrical/in-room equipment issue{room_note}. '
                    'We have logged a maintenance request to get this fixed as soon as possible.'
                )
            elif re.search(r'\b(?:smell|odor|stink|mold|mildew|musty|bug|ant|cockroach|mice|pest|bed|mattress|chair|desk|fridge|kettle|fan|safe|phone|railing)\b', t):
                base_parts.append(
                    f'We are sorry about the room condition/appliance issue{room_note}. '
                    'We have scheduled our maintenance team to inspect and resolve it promptly.'
                )
            else:
                base_parts.append(
                    f'We are sorry about the issue{room_note}. '
                    'We have logged a maintenance repair request and will address it as soon as possible.'
                )
        elif topic == 'amenities':
            detail_items: list[str] = []
            if re.search(r'\b(?:wi-?fi|internet|password)\b', t):
                detail_items.append('Wi-Fi network and access details')
            if re.search(r'\bbreakfast\b', t):
                detail_items.append('breakfast hours and dining details')
            if re.search(r'\b(?:parking|garage)\b', t):
                detail_items.append('guest parking and access details')
            if re.search(r'\b(?:luggage|bag)\b', t):
                detail_items.append('luggage storage at reception')
            if re.search(r'\b(?:check[- ]?in|check[- ]?out)\b', t):
                detail_items.append('check-in/check-out timing')
            if re.search(r'\b(?:directions?|taxi|shuttle|airport|station|train|bus)\b', t):
                detail_items.append('directions and local transport options')
            if re.search(r'\b(?:gym|fitness|pool|swimming|spa|restaurant|bar|laundry|pet|dogs?|cats?)\b', t):
                detail_items.append('hotel facilities and services')
            if re.search(r'\b(?:towel|blanket|pillow|iron|hairdryer|kettle|fridge|safe|adapter)\b', t):
                detail_items.append('your requested room items')
            if detail_items:
                joined = ', '.join(detail_items)
                base_parts.append(
                    f'Thank you for reaching out regarding {joined}; our front desk team will provide the exact details and assist you shortly.'
                )
            else:
                base_parts.append(_TOPIC_PHRASES['amenities'])
        elif topic in _TOPIC_PHRASES:
            base_parts.append(_TOPIC_PHRASES[topic])

    if not base_parts:
        base_parts.append(_TOPIC_PHRASES['question'])

    guest_name = str((booking or {}).get('guest') or '').strip()
    if guest_name and 'safety' not in seen:
        first = guest_name.split()[0]
        return f'Hello {first}, ' + ' '.join(base_parts)
    return ' '.join(base_parts)


def should_escalate(topics: list[str]) -> bool:
    """Only safety and refund messages may be escalated."""
    return bool(ESCALATE_TOPICS & set(topics))


# ---------------------------------------------------------------------------
# API Client with Rate Limiting, Retries & Uncertain-POST Protection
# ---------------------------------------------------------------------------

class APIAuthError(RuntimeError):
    """Raised when the API rejects credentials (401/403)."""


class APITLSError(RuntimeError):
    """Raised when TLS certificate verification fails deterministically."""


class APIDayFinishedError(RuntimeError):
    """Raised when the server reports the hotel day has ended (HTTP 410)."""


class APITransientError(RuntimeError):
    """Raised when a GET request exhausts transient retries during a temporary outage."""


class UncertainActionError(RuntimeError):
    """Raised when a mutating POST request has an uncertain server outcome."""


@dataclass
class PostResult:
    """Result of a mutating API POST request."""

    ok: bool
    status_code: int
    data: dict[str, Any] | None = None
    error_detail: str = ''
    permanent_reject: bool = False
    transient: bool = False
    uncertain: bool = False


def build_ssl_context(ca_file: str | None = None) -> ssl.SSLContext:
    """Build a strict TLS verification context, filtering expired/stale Windows CA store entries."""
    if ca_file:
        return ssl.create_default_context(cafile=ca_file)
    if os.getenv('SSL_CERT_FILE') or os.getenv('SSL_CERT_DIR'):
        return ssl.create_default_context()

    if os.name == 'nt' and hasattr(ssl, 'enum_certificates'):
        now = time.time()
        pems: list[str] = []
        for cert_der, enc, trust in ssl.enum_certificates('ROOT'):
            if enc != 'x509_asn':
                continue
            if trust is not True and not (isinstance(trust, (set, frozenset)) and ssl.Purpose.SERVER_AUTH.oid in trust):
                continue
            pem = ssl.DER_cert_to_PEM_cert(cert_der)
            # Filter out expired root CAs (e.g. DST Root CA X3) and ignore Windows 'CA' intermediate cache
            try:
                probe = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
                probe.load_verify_locations(cadata=pem)
                cas = probe.get_ca_certs()
                if cas:
                    not_after = cas[0].get('notAfter')
                    if not_after and ssl.cert_time_to_seconds(not_after) <= now:
                        continue
            except Exception:
                continue
            pems.append(pem)
        if pems:
            ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
            ctx.verify_mode = ssl.CERT_REQUIRED
            ctx.check_hostname = True
            ctx.load_verify_locations(cadata=''.join(pems))
            return ctx

    return ssl.create_default_context()


class API:
    """Rate-limited HTTP client for the Hotel v1 API."""

    def __init__(
        self,
        key: str,
        base_url: str = BASE_URL,
        clock: HotelClock | None = None,
        logger: logging.Logger | None = None,
        timeout: float = REQUEST_TIMEOUT_SEC,
        opener: Any = urlopen,
        ssl_context: ssl.SSLContext | None = None,
    ) -> None:
        self.key = key
        self.base_url = base_url.rstrip('/')
        self.clock = clock or HotelClock()
        self.logger = logger or logging.getLogger('hotel_agent')
        self.timeout = timeout
        self.opener = opener
        if ssl_context is None and opener is urlopen:
            ssl_context = build_ssl_context()
        self.ssl_context = ssl_context
        self.now = 0
        self._recent_calls: deque[float] = deque()
        self._last_call_at = 0.0
        self.total_requests = 0
        self._parsed_base = urlsplit(self.base_url)
        self._base_path = self._parsed_base.path.rstrip('/')
        self._conn: http.client.HTTPConnection | None = None
        self._conn_last_used = 0.0

    def _wait_rate_limit(self) -> None:
        """Enforce <= 5 requests per 1.0s sliding window and >= 0.21s spacing."""
        while True:
            now_mono = time.monotonic()
            while self._recent_calls and (now_mono - self._recent_calls[0]) >= 1.0:
                self._recent_calls.popleft()

            wait_spacing = MIN_REQUEST_INTERVAL_SEC - (now_mono - self._last_call_at)
            wait_window = 0.0
            if len(self._recent_calls) >= MAX_REQUESTS_PER_SEC:
                wait_window = 1.01 - (now_mono - self._recent_calls[0])

            delay = max(wait_spacing, wait_window, 0.0)
            if delay <= 0.0:
                stamp = time.monotonic()
                self._recent_calls.append(stamp)
                self._last_call_at = stamp
                return
            time.sleep(delay)

    def _close_conn(self) -> None:
        if self._conn is not None:
            try:
                self._conn.close()
            except Exception:
                pass
            self._conn = None

    def _raw_request(self, path: str, body: dict[str, Any] | None = None) -> tuple[int, dict[str, Any]]:
        self._wait_rate_limit()
        self.total_requests += 1
        payload = None if body is None else json.dumps(body).encode('utf-8')
        method = 'GET' if body is None else 'POST'
        headers = {
            'Authorization': f'Bearer {self.key}',
            'Content-Type': 'application/json',
            'Accept': 'application/json',
        }
        full_url = self.base_url + path

        if self.opener is urlopen and self._parsed_base.scheme in ('http', 'https') and self._parsed_base.hostname:
            # Close potentially-idle keep-alive sockets before mutating POSTs to avoid server keepAliveTimeout FINs
            if body is not None and self._conn is not None and (time.monotonic() - self._conn_last_used) > 2.0:
                self._close_conn()
            if self._conn is None:
                host = self._parsed_base.hostname
                port = self._parsed_base.port
                if self._parsed_base.scheme == 'https':
                    self._conn = http.client.HTTPSConnection(
                        host, port=port, timeout=self.timeout, context=self.ssl_context
                    )
                else:
                    self._conn = http.client.HTTPConnection(host, port=port, timeout=self.timeout)
            try:
                headers['Connection'] = 'keep-alive'
                self._conn.request(method, self._base_path + path, body=payload, headers=headers)
                res = self._conn.getresponse()
                status = res.status
                reason = res.reason
                hdrs = res.headers
                raw = res.read()
                will_close = res.will_close
            except Exception:
                self._close_conn()
                raise
            self._conn_last_used = time.monotonic()
            if will_close or str(hdrs.get('Connection') or '').lower() == 'close':
                self._close_conn()
            if status >= 400:
                raise HTTPError(full_url, status, reason, hdrs, io.BytesIO(raw))
        else:
            req = Request(full_url, data=payload, method=method, headers=headers)
            open_kwargs: dict[str, Any] = {'timeout': self.timeout}
            if self.ssl_context is not None and self.opener is urlopen:
                open_kwargs['context'] = self.ssl_context
            with self.opener(req, **open_kwargs) as res:
                status = getattr(res, 'status', 200)
                raw = res.read()
        data = json.loads(raw.decode('utf-8')) if raw else {}
        if not isinstance(data, dict):
            raise ValueError(f'Expected JSON object from {path}, got {type(data).__name__}')
        parsed_time = parse_minutes(data.get('hotel_time'))
        if parsed_time is not None:
            self.now = parsed_time
            self.clock.now = parsed_time
        if data.get('success') is False or data.get('error'):
            raise ValueError(f'API error payload from {path}: {data}')
        return status, data

    def get(self, path: str, max_retries: int = 3) -> dict[str, Any]:
        """Execute an idempotent GET request with bounded fast backoff on transient failures."""
        attempt = 0
        while True:
            try:
                _, data = self._raw_request(path, body=None)
                return data
            except HTTPError as exc:
                detail = _safe_read_http_error(exc)
                if exc.code in (401, 403):
                    raise APIAuthError(f'Authentication failed ({exc.code}) on GET {path}: {detail}') from exc
                if exc.code == 410:
                    raise APIDayFinishedError(f'Hotel day finished (HTTP 410 on GET {path}): {detail}') from exc
                retryable = exc.code == 429 or exc.code >= 500
                if not retryable:
                    raise
                if attempt >= max_retries:
                    raise APITransientError(f'GET {path} failed with HTTP {exc.code} after {attempt + 1} attempts: {detail}') from exc
                delay = _backoff_delay(attempt, exc.headers.get('Retry-After') if exc.headers else None)
                self.logger.warning('GET %s returned HTTP %s; retrying in %.2fs (%s)', path, exc.code, delay, detail)
                time.sleep(delay)
            except (URLError, TimeoutError, http.client.HTTPException, json.JSONDecodeError, ValueError, OSError) as exc:
                if isinstance(exc, ssl.SSLCertVerificationError) or (
                    isinstance(exc, URLError) and isinstance(exc.reason, ssl.SSLCertVerificationError)
                ):
                    raise APITLSError(f'TLS certificate verification failed on GET {path}: {exc}') from exc
                if attempt >= max_retries:
                    raise APITransientError(f'GET {path} failed after {attempt + 1} attempts: {exc}') from exc
                delay = _backoff_delay(attempt, None)
                self.logger.warning('GET %s failed (%s); retrying in %.2fs', path, exc, delay)
                time.sleep(delay)
            attempt += 1

    def post(self, path: str, body: dict[str, Any], max_rate_limit_retries: int = 2) -> PostResult:
        """Execute a non-idempotent POST request without halting on temporary 503 outages or blindly retrying uncertain drops."""
        rl_attempt = 0
        while True:
            try:
                status, data = self._raw_request(path, body=body)
                return PostResult(ok=True, status_code=status, data=data)
            except HTTPError as exc:
                detail = _safe_read_http_error(exc)
                if exc.code in (401, 403):
                    raise APIAuthError(f'Authentication failed ({exc.code}) on POST {path}: {detail}') from exc
                if exc.code == 410:
                    raise APIDayFinishedError(f'Hotel day finished (HTTP 410 on POST {path}): {detail}') from exc
                if exc.code == 429:
                    if rl_attempt >= max_rate_limit_retries:
                        return PostResult(
                            ok=False, status_code=429, error_detail=detail, permanent_reject=False, transient=True
                        )
                    delay = _backoff_delay(rl_attempt, exc.headers.get('Retry-After') if exc.headers else None)
                    self.logger.warning('POST %s rate-limited (429); waiting %.2fs before retry', path, delay)
                    time.sleep(delay)
                    rl_attempt += 1
                    continue
                if exc.code in (502, 503, 504):
                    # Explicit service-unavailable outage ("The hotel system is not responding."):
                    # server rejected before acting, safe to reconcile/retry without halting.
                    return PostResult(
                        ok=False,
                        status_code=exc.code,
                        error_detail=detail,
                        permanent_reject=False,
                        transient=True,
                        uncertain=False,
                    )
                if exc.code >= 500:
                    # Mid-flight 500: outcome uncertain
                    return PostResult(
                        ok=False,
                        status_code=exc.code,
                        error_detail=detail,
                        permanent_reject=False,
                        transient=True,
                        uncertain=True,
                    )
                if 400 <= exc.code < 500:
                    return PostResult(
                        ok=False,
                        status_code=exc.code,
                        error_detail=detail,
                        permanent_reject=True,
                    )
                return PostResult(
                    ok=False,
                    status_code=exc.code,
                    error_detail=detail,
                    transient=True,
                    uncertain=True,
                )
            except (URLError, TimeoutError, http.client.HTTPException, json.JSONDecodeError, ValueError, OSError) as exc:
                if isinstance(exc, ssl.SSLCertVerificationError) or (
                    isinstance(exc, URLError) and isinstance(exc.reason, ssl.SSLCertVerificationError)
                ):
                    raise APITLSError(f'TLS certificate verification failed on POST {path}: {exc}') from exc
                return PostResult(
                    ok=False,
                    status_code=0,
                    error_detail=str(exc),
                    permanent_reject=False,
                    transient=True,
                    uncertain=True,
                )

    def call(self, path: str, body: dict[str, Any] | None = None) -> dict[str, Any]:
        """Backwards-compatible request helper."""
        if body is None:
            return self.get(path)
        res = self.post(path, body)
        if not res.ok:
            raise RuntimeError(f'POST {path} rejected ({res.status_code}): {res.error_detail}')
        return res.data or {}


def _safe_read_http_error(exc: HTTPError) -> str:
    try:
        raw = exc.read()
        return raw.decode('utf-8', errors='replace')[:300]
    except Exception:
        return str(exc.reason or '')


def _backoff_delay(attempt: int, retry_after: str | None) -> float:
    if retry_after:
        try:
            return min(15.0, max(0.25, float(retry_after)))
        except ValueError:
            pass
    base = min(3.0, 0.25 * (2 ** attempt))
    return base + random.uniform(0.05, 0.2)


def rows(data: dict[str, Any], key: str) -> list[dict[str, Any]]:
    """Extract list payload from flexible API envelopes ({key: [...]} or {data: [...]})."""
    result: Any = data.get(key)
    if result is None:
        result = data.get('data')
    if isinstance(result, dict):
        result = result.get(key)
    if not isinstance(result, list):
        raise ValueError(f'Unexpected {key} response shape: {data}')
    return result


# ---------------------------------------------------------------------------
# Persistent State & Domain Records
# ---------------------------------------------------------------------------

@dataclass
class MessageTask:
    message_id: str
    booking_id: str
    text: str
    received_at: int
    topics: list[str]
    escalate: bool
    internal_topics: list[str] = field(default_factory=list)
    raw_message_id: Any = None
    attempts: int = 0
    last_error: str = ''
    dead_letter: bool = False
    uncertain_hold: bool = False


@dataclass
class RepairTask:
    room: str
    reported_at: int
    reason: str
    raw_room: Any = None
    urgent: bool = False
    occupied_when_reported: bool = False


@dataclass
class NoticeRecord:
    notice_id: str
    text: str
    occurred_at: int
    deadline_at: int | None
    category: str
    auto_handled: bool
    status: str  # 'resolved' | 'monitoring' | 'manual_required'
    action_summary: str
    affected_rooms: list[str] = field(default_factory=list)
    last_alerted_at: int | None = None
    expires_at: int | None = None


@dataclass
class RelocationTask:
    booking_id: str
    from_room: str
    notice_id: str
    reported_at: int
    deadline_at: int | None = None
    reason: str = ''


def api_key_fingerprint(key: str) -> str:
    """One-way truncated hash of the API key to detect key changes without storing secrets."""
    return hashlib.sha256(key.encode('utf-8')).hexdigest()[:16]


class StateStore:
    """Atomic JSON persistence for restart recovery."""

    def __init__(self, path: str = DEFAULT_STATE_FILE) -> None:
        self.path = path

    def load(self, fingerprint: str, logger: logging.Logger) -> dict[str, Any] | None:
        if not self.path or not os.path.exists(self.path):
            return None
        try:
            with open(self.path, 'r', encoding='utf-8') as f:
                data = json.load(f)
        except (OSError, json.JSONDecodeError) as exc:
            backup = f'{self.path}.corrupt.{int(time.time())}'
            try:
                os.replace(self.path, backup)
            except OSError:
                pass
            logger.error('Corrupt state file %s moved to %s (%s); starting fresh', self.path, backup, exc)
            return None

        if not isinstance(data, dict):
            return None
        saved_fp = data.get('key_fingerprint')
        if saved_fp and saved_fp != fingerprint:
            logger.warning('State file %s belongs to a different API key; ignoring previous state', self.path)
            return None
        return data

    def save(self, state: dict[str, Any]) -> None:
        if not self.path:
            return
        parent = os.path.dirname(os.path.abspath(self.path))
        if parent:
            os.makedirs(parent, exist_ok=True)
        tmp_path = f'{self.path}.tmp'
        with open(tmp_path, 'w', encoding='utf-8') as f:
            json.dump(state, f, indent=2, sort_keys=True)
        os.replace(tmp_path, self.path)

    def archive(self, reason: str, logger: logging.Logger | None = None) -> None:
        """Archive and remove the active state file so a prior run cannot contaminate a new run."""
        if not self.path or not os.path.exists(self.path):
            return
        stamp = datetime.now().strftime('%Y%m%d_%H%M%S')
        archived = f'{self.path}.{reason}.{stamp}.bak'
        try:
            os.replace(self.path, archived)
            if logger:
                logger.info('Archived previous state file to %s (%s)', archived, reason)
        except OSError as exc:
            if logger:
                logger.warning('Could not archive %s (%s); removing instead', self.path, exc)
            try:
                os.remove(self.path)
            except OSError:
                pass


# ---------------------------------------------------------------------------
# Flexible Emergency Notice Handler
# ---------------------------------------------------------------------------

_NUMBER_WORDS: dict[str, float] = {
    'a': 1.0,
    'an': 1.0,
    'one': 1.0,
    'two': 2.0,
    'three': 3.0,
    'four': 4.0,
    'five': 5.0,
    'six': 6.0,
    'seven': 7.0,
    'eight': 8.0,
    'nine': 9.0,
    'ten': 10.0,
    'fifteen': 15.0,
    'twenty': 20.0,
    'thirty': 30.0,
    'forty': 40.0,
    'forty-five': 45.0,
    'forty five': 45.0,
    'fifty': 50.0,
    'sixty': 60.0,
    'ninety': 90.0,
    'half': 0.5,
    'half an': 0.5,
}
_NUM_TOKEN_PAT = r'(?:\d+(?:\.\d+)?|half\s+an|half|forty[- ]five|an|a|one|two|three|four|five|six|seven|eight|nine|ten|fifteen|twenty|thirty|forty|fifty|sixty|ninety)'


def _parse_num_token(tok: str) -> float | None:
    s = re.sub(r'\s+', ' ', tok.strip().lower())
    if s in _NUMBER_WORDS:
        return _NUMBER_WORDS[s]
    try:
        return float(s)
    except ValueError:
        return None


def parse_notice_deadline(payload: dict[str, Any], text: str, occurred_at: int) -> int | None:
    """Extract a deadline in hotel minutes from structured fields or natural language."""
    for field_name in ('deadline', 'due_at', 'by', 'expires_at', 'deadline_time'):
        if payload.get(field_name) is not None:
            parsed = parse_minutes(payload.get(field_name))
            if parsed is not None:
                return parsed

    t = text.lower()
    range_match = re.search(
        r'\b(?:from|between)\s+(\d{1,2}:\d{2}(?:\s*(?:am|pm))?)\s+(?:to|and|-)\s+(\d{1,2}:\d{2}(?:\s*(?:am|pm))?)\b',
        t,
    )
    if range_match:
        return parse_minutes(range_match.group(1))

    abs_match = re.search(r'\b(?:by|before|until|at)\s+(\d{1,2}:\d{2}(?:\s*(?:am|pm))?)\b', t)
    if abs_match:
        return parse_minutes(abs_match.group(1))

    rel_min = re.search(rf'\b(?:within|in)\s+({_NUM_TOKEN_PAT})\s*(?:min|minute|minutes|mins|m)\b', t)
    if rel_min:
        val = _parse_num_token(rel_min.group(1))
        if val is not None:
            return add_hotel_minutes(occurred_at, int(round(val)))

    rel_hr = re.search(rf'\b(?:within|in)\s+({_NUM_TOKEN_PAT})\s*(?:hr|hrs|hour|hours)\b', t)
    if rel_hr:
        val = _parse_num_token(rel_hr.group(1))
        if val is not None:
            return add_hotel_minutes(occurred_at, int(round(val * 60)))

    return None


def parse_notice_hold_until(
    payload: dict[str, Any], text: str, occurred_at: int, deadline: int | None, default_hold_min: int = 30
) -> int | None:
    """Compute deadline + holding duration for inspection or timed room-hold notices."""
    t = text.lower()
    range_match = re.search(
        r'\b(?:from|between)\s+(\d{1,2}:\d{2}(?:\s*(?:am|pm))?)\s+(?:to|and|-)\s+(\d{1,2}:\d{2}(?:\s*(?:am|pm))?)\b',
        t,
    )
    if range_match:
        end_m = parse_minutes(range_match.group(2))
        if end_m is not None:
            return end_m

    hold_mins: int | None = None
    for field_name in ('hold_minutes', 'holding_minutes', 'holding_duration', 'duration_minutes', 'duration'):
        val = payload.get(field_name)
        if isinstance(val, (int, float)) and val > 0:
            hold_mins = int(round(float(val)))
            break

    if hold_mins is None:
        dur_min = re.search(rf'\b(?:for|lasting|duration(?:\s+of)?)\s+({_NUM_TOKEN_PAT})\s*(?:min|minute|minutes|mins|m)\b', t)
        if dur_min:
            val = _parse_num_token(dur_min.group(1))
            if val is not None:
                hold_mins = int(round(val))
        else:
            dur_hr = re.search(rf'\b(?:for|lasting|duration(?:\s+of)?)\s+({_NUM_TOKEN_PAT})\s*(?:hr|hrs|hour|hours)\b', t)
            if dur_hr:
                val = _parse_num_token(dur_hr.group(1))
                if val is not None:
                    hold_mins = int(round(val * 60))

    if hold_mins is not None:
        base = deadline if deadline is not None else occurred_at
        return add_hotel_minutes(base, hold_mins)

    until_match = re.search(r'\buntil\s+(\d{1,2}:\d{2}(?:\s*(?:am|pm))?)\b', t)
    if until_match:
        return parse_minutes(until_match.group(1))

    if deadline is not None and default_hold_min > 0:
        return add_hotel_minutes(deadline, default_hold_min)
    return None


def extract_rooms_and_floors(text: str, all_room_ids: list[str]) -> list[str]:
    """Extract affected room numbers from room mentions or floor mentions in notice text."""
    t = text.lower()
    rooms: set[str] = set()

    # Specific 3-digit room numbers (101..405)
    for m in re.findall(r'\b([1-4]0[1-5])\b', t):
        rooms.add(m)

    # Whole-floor notices (e.g., "floor 2 closed", "2nd floor water shutoff")
    for floor_num, floor_pat in _FLOOR_WORDS:
        if re.search(floor_pat, t):
            for rid in all_room_ids:
                if rid.startswith(str(floor_num)):
                    rooms.add(rid)
            if not all_room_ids:
                for suffix in ('01', '02', '03', '04', '05'):
                    rooms.add(f'{floor_num}{suffix}')

    return sorted(rooms)


# ---------------------------------------------------------------------------
# Core Autonomous Hotel Agent
# ---------------------------------------------------------------------------

def _hash_event(e: dict[str, Any]) -> str:
    return hashlib.sha256(json.dumps(e, sort_keys=True).encode('utf-8')).hexdigest()[:16]


def _extract_run_id(status: dict[str, Any]) -> str | None:
    for k in ('run_id', 'day_id', 'session_id', 'practice_id', 'simulation_id', 'started_at'):
        val = status.get(k)
        if val is not None and str(val) != '':
            return str(val)
    return None


class Hotel:
    """Event-driven autonomous hotel manager."""

    def __init__(
        self,
        api: API,
        state_file: str | None = DEFAULT_STATE_FILE,
        blocked_file: str = DEFAULT_BLOCKED_FILE,
        notice_file: str = DEFAULT_NOTICE_FILE,
        commands_file: str = DEFAULT_COMMANDS_FILE,
        logger: logging.Logger | None = None,
        fresh: bool = False,
    ) -> None:
        self.a = api
        self.logger = logger or logging.getLogger('hotel_agent')
        self.blocked_file = blocked_file
        self.notice_file = notice_file
        self.commands_file = commands_file
        self.store = StateStore(state_file) if state_file else None
        self.fingerprint = api_key_fingerprint(api.key)

        self._init_empty_state()

        if self.store is not None:
            if fresh:
                self.store.archive('fresh', self.logger)
            else:
                saved = self.store.load(self.fingerprint, self.logger)
                if saved is not None:
                    if saved.get('completed'):
                        self.store.archive('completed', self.logger)
                    else:
                        self._restore_state(saved)
                        self._needs_run_verification = True

        self._load_manual_blocked()
        if self.manual_blocked:
            self.logger.warning(
                'STARTUP NOTICE: %s is currently blocking rooms %s; verify these blocks apply to this run.',
                self.blocked_file,
                sorted(self.manual_blocked),
            )

    def _init_empty_state(self) -> None:
        # Persistent core state
        self.cursor: Any = 0
        self.seen: set[str] = set()
        self.book: dict[str, dict[str, Any]] = {}
        self.overrides: dict[str, dict[str, Any]] = {}
        self.wait: dict[str, int] = {}
        self.expired_wait: set[str] = set()
        self.assigned: dict[str, str] = {}
        self.dirty: dict[str, int] = {}
        self.clean_busy: dict[str, int] = {}
        self.repairs: dict[str, RepairTask] = {}
        self.repair_busy: dict[str, Any] | None = None
        self.messages: dict[str, MessageTask] = {}
        self.replied: set[str] = set()
        self.notices: dict[str, NoticeRecord] = {}
        self.pending_relocations: dict[str, RelocationTask] = {}
        self.reserved_rooms: dict[str, str] = {}
        self.urgent_clean_rooms: dict[str, int] = {}
        self.temp_room_blocks_until: dict[str, int] = {}
        self.no_clean_rooms: set[str] = set()
        self.auto_blocked: set[str] = set()
        self.manual_blocked: set[str] = set()
        self.max_cleaners: int = DEFAULT_MAX_CLEANERS
        self.cleaners_paused_until: int | None = None
        self.repairs_paused_until: int | None = None
        self.paused: bool = False
        self.uncertain_actions: dict[str, dict[str, Any]] = {}
        self.pending_uncertain_action: dict[str, Any] | None = None
        self.first_event_id: str | None = None
        self.first_event_hash: str | None = None
        self.run_id: str | None = None
        self.last_hotel_time: int | None = None
        self.completed: bool = False

        # Runtime tracking
        self.command_queue: queue.Queue[str] = queue.Queue()
        self.last_rooms: list[dict[str, Any]] = []
        self._prev_occupied_rooms: dict[str, str] = {}
        self._warned_wait_sla: set[str] = set()
        self._warned_clean_sla: set[str] = set()
        self._warned_repair_sla: set[str] = set()
        self._last_summary_at: int | None = None
        self._dirty_state = False
        self._needs_run_verification = False
        self._logged_schemas: set[str] = set()
        self._last_bookings_refresh_at: int | None = None
        self._bookings_refresh_needed: bool = True
        self._bookings_next_page: int | None = None
        self._bookings_next_path: str | None = None
        self._bookings_seen_sigs: set[tuple[str, ...]] = set()
        self._missing_type_refreshed: dict[str, int] = {}
        self._tick_count: int = 0
        self._ends_at: int | None = None
        self._transient_cooldown_until: float = 0.0
        self._repair_retry_after: float = 0.0

    @property
    def blocked(self) -> set[str]:
        return self.manual_blocked | self.auto_blocked

    def _mark_dirty_state(self) -> None:
        self._dirty_state = True

    def _restore_state(self, data: dict[str, Any]) -> None:
        self.cursor = data.get('cursor', 0)
        self.seen = {str(x) for x in data.get('seen', [])}
        self.book = dict(data.get('book', {}))
        self.overrides = dict(data.get('overrides', {}))
        self.wait = {str(k): int(v) for k, v in data.get('wait', {}).items()}
        self.expired_wait = {str(x) for x in data.get('expired_wait', [])}
        self.assigned = {str(k): str(v) for k, v in data.get('assigned', {}).items()}
        self.dirty = {str(k): int(v) for k, v in data.get('dirty', {}).items()}
        self.clean_busy = {str(k): int(v) for k, v in data.get('clean_busy', {}).items()}
        self.repairs = {
            str(k): RepairTask(**v) for k, v in data.get('repairs', {}).items()
        }
        self.repair_busy = data.get('repair_busy')
        self.messages = {
            str(k): MessageTask(**v) for k, v in data.get('messages', {}).items()
        }
        self.replied = {str(x) for x in data.get('replied', [])}
        self.notices = {
            str(k): NoticeRecord(**v) for k, v in data.get('notices', {}).items()
        }
        self.pending_relocations = {
            str(k): RelocationTask(**v) for k, v in data.get('pending_relocations', {}).items()
        }
        self.reserved_rooms = {str(k): str(v) for k, v in data.get('reserved_rooms', {}).items()}
        self.urgent_clean_rooms = {str(k): int(v) for k, v in data.get('urgent_clean_rooms', {}).items()}
        self.temp_room_blocks_until = {str(k): int(v) for k, v in data.get('temp_room_blocks_until', {}).items()}
        self.no_clean_rooms = {str(x) for x in data.get('no_clean_rooms', [])}
        self.auto_blocked = {str(x) for x in data.get('auto_blocked', [])}
        self.max_cleaners = int(data.get('max_cleaners', DEFAULT_MAX_CLEANERS))
        self.cleaners_paused_until = data.get('cleaners_paused_until')
        self.repairs_paused_until = data.get('repairs_paused_until')
        self.paused = bool(data.get('paused', False))
        self.uncertain_actions = {str(k): dict(v) for k, v in data.get('uncertain_actions', {}).items()}
        self.pending_uncertain_action = data.get('pending_uncertain_action')
        if self.pending_uncertain_action:
            legacy_path = str(self.pending_uncertain_action.get('path') or '')
            legacy_body = self.pending_uncertain_action.get('body') or {}
            legacy_key = self._make_action_key(legacy_path, legacy_body)
            if legacy_key:
                self.uncertain_actions.setdefault(
                    legacy_key,
                    {**self.pending_uncertain_action, 'polls_seen': 0},
                )
            self.pending_uncertain_action = None
        self.first_event_id = data.get('first_event_id')
        self.first_event_hash = data.get('first_event_hash')
        self.run_id = data.get('run_id')
        self.last_hotel_time = data.get('last_hotel_time')
        self.completed = bool(data.get('completed', False))
        self._prev_occupied_rooms = {
            str(k): str(v) for k, v in data.get('prev_occupied_rooms', {}).items()
        }
        self.logger.info(
            'Restored persisted state: cursor=%s bookings=%d waiting=%d messages=%d dirty=%d repairs=%d uncertain=%d',
            self.cursor,
            len(self.book),
            len(self.wait),
            len(self.messages),
            len(self.dirty),
            len(self.repairs),
            len(self.uncertain_actions),
        )

    def save_state(self) -> None:
        if self.store is None:
            return
        payload = {
            'key_fingerprint': self.fingerprint,
            'cursor': self.cursor,
            'seen': sorted(self.seen),
            'book': self.book,
            'overrides': self.overrides,
            'wait': self.wait,
            'expired_wait': sorted(self.expired_wait),
            'assigned': self.assigned,
            'dirty': self.dirty,
            'clean_busy': self.clean_busy,
            'repairs': {k: asdict(v) for k, v in self.repairs.items()},
            'repair_busy': self.repair_busy,
            'messages': {k: asdict(v) for k, v in self.messages.items()},
            'replied': sorted(self.replied),
            'notices': {k: asdict(v) for k, v in self.notices.items()},
            'pending_relocations': {k: asdict(v) for k, v in self.pending_relocations.items()},
            'reserved_rooms': self.reserved_rooms,
            'urgent_clean_rooms': self.urgent_clean_rooms,
            'temp_room_blocks_until': self.temp_room_blocks_until,
            'no_clean_rooms': sorted(self.no_clean_rooms),
            'auto_blocked': sorted(self.auto_blocked),
            'max_cleaners': self.max_cleaners,
            'cleaners_paused_until': self.cleaners_paused_until,
            'repairs_paused_until': self.repairs_paused_until,
            'paused': self.paused,
            'uncertain_actions': self.uncertain_actions,
            'pending_uncertain_action': self.pending_uncertain_action,
            'first_event_id': self.first_event_id,
            'first_event_hash': self.first_event_hash,
            'run_id': self.run_id,
            'last_hotel_time': self.a.now if self.a.clock.now is not None else self.last_hotel_time,
            'completed': self.completed,
            'prev_occupied_rooms': self._prev_occupied_rooms,
        }
        self.store.save(payload)
        self._dirty_state = False

    def _load_manual_blocked(self) -> None:
        if not self.blocked_file or not os.path.exists(self.blocked_file):
            return
        try:
            with open(self.blocked_file, 'r', encoding='utf-8') as f:
                raw = json.load(f)
            if isinstance(raw, list):
                new_blocked = {str(x) for x in raw}
                if new_blocked != self.manual_blocked:
                    self.manual_blocked = new_blocked
                    self.logger.info('Loaded manual blocked rooms from %s: %s', self.blocked_file, sorted(new_blocked))
        except (OSError, json.JSONDecodeError) as exc:
            self.logger.warning('Could not parse %s (%s); keeping previous manual block list', self.blocked_file, exc)

    def _save_manual_blocked(self) -> None:
        if not self.blocked_file:
            return
        tmp = f'{self.blocked_file}.tmp'
        with open(tmp, 'w', encoding='utf-8') as f:
            json.dump(sorted(self.manual_blocked), f, indent=2)
        os.replace(tmp, self.blocked_file)

    # -----------------------------------------------------------------------
    # Event Ingestion & Booking State Management
    # -----------------------------------------------------------------------

    def _log_schema_once(self, endpoint: str, data: dict[str, Any], items: list[dict[str, Any]] | None = None) -> None:
        """Log sanitized API envelope and field names once per endpoint for live diagnostics."""
        if endpoint in self._logged_schemas:
            return
        self._logged_schemas.add(endpoint)
        item_keys = sorted(items[0].keys()) if items else []
        count_str = str(len(items)) if items is not None else '-'
        self.logger.info(
            'API SCHEMA %s: top_keys=%s items=%s item_keys=%s',
            endpoint,
            sorted(data.keys()),
            count_str,
            item_keys,
        )

    def _merge_bookings_items(self, items: list[dict[str, Any]]) -> None:
        for b in items:
            bid = str(b['booking_id'])
            merged = {**self.book.get(bid, {}), **b, **self.overrides.get(bid, {})}
            self.book[bid] = merged

    def _next_bookings_path(self, data: dict[str, Any], cur_page_num: int) -> tuple[str | None, int | None]:
        container = data.get('data') if isinstance(data.get('data'), dict) else data
        raw_next = container.get('next', container.get('next_cursor'))
        has_more = container.get('has_more')
        total_pages = container.get('total_pages') or container.get('pages')
        cur_page = container.get('page')

        if raw_next is not None and str(raw_next) != '' and has_more is not False:
            param = 'cursor' if 'next_cursor' in container and 'next' not in container else 'after'
            return f'/bookings?{param}={raw_next}', None
        if total_pages and isinstance(cur_page, int) and cur_page < int(total_pages):
            nxt = cur_page + 1
            return f'/bookings?page={nxt}', nxt
        if has_more is True:
            nxt = cur_page_num + 1
            return f'/bookings?page={nxt}', nxt
        return None, None

    def refresh_bookings(self, force: bool = False) -> None:
        """Fetch all /bookings pages and merge under newer event-driven overrides."""
        now = self.a.now
        if (
            not force
            and not self._bookings_refresh_needed
            and self._last_bookings_refresh_at is not None
            and elapsed_minutes(self._last_bookings_refresh_at, now) < BOOKINGS_REFRESH_INTERVAL_HOTEL_MIN
        ):
            return

        seen_page_sigs: set[tuple[str, ...]] = set()
        path = '/bookings'
        page_num = 1
        total_fetched = 0

        for _ in range(MAX_BOOKING_PAGES_PER_REFRESH):
            data = self.a.get(path)
            items = rows(data, 'bookings')
            self._log_schema_once('/bookings', data, items)
            if not items:
                break

            sig = tuple(str(b.get('booking_id')) for b in items)
            if sig in seen_page_sigs:
                break
            seen_page_sigs.add(sig)
            self._merge_bookings_items(items)
            total_fetched += len(items)

            next_path, next_num = self._next_bookings_path(data, page_num)
            if not next_path:
                break
            path = next_path
            if next_num is not None:
                page_num = next_num

        self._last_bookings_refresh_at = self.a.now
        self._bookings_refresh_needed = False
        self._bookings_next_path = None
        self._bookings_next_page = None
        self._bookings_seen_sigs.clear()
        if total_fetched:
            self.logger.debug('Refreshed %d bookings from /bookings', total_fetched)

    def refresh_bookings_step(self) -> None:
        """Non-blocking background 1-page /bookings refresh run only when no arrivals/relocations are waiting."""
        now = self.a.now
        if self._bookings_next_path is None:
            if (
                not self._bookings_refresh_needed
                and self._last_bookings_refresh_at is not None
                and elapsed_minutes(self._last_bookings_refresh_at, now) < BOOKINGS_REFRESH_INTERVAL_HOTEL_MIN
            ):
                return
            self._bookings_next_path = '/bookings'
            self._bookings_next_page = 1
            self._bookings_seen_sigs.clear()

        try:
            data = self.a.get(self._bookings_next_path, max_retries=0)
        except APITransientError as exc:
            self.logger.debug('Skipping busy background /bookings refresh (%s)', exc)
            if not self._bookings_refresh_needed:
                self._last_bookings_refresh_at = now
                self._bookings_next_path = None
                self._bookings_next_page = None
                self._bookings_seen_sigs.clear()
            return
        items = rows(data, 'bookings')
        self._log_schema_once('/bookings', data, items)
        sig = tuple(str(b.get('booking_id')) for b in items)
        if items and sig not in self._bookings_seen_sigs:
            self._bookings_seen_sigs.add(sig)
            self._merge_bookings_items(items)
            next_path, next_num = self._next_bookings_path(data, self._bookings_next_page or 1)
            if next_path and len(self._bookings_seen_sigs) < MAX_BOOKING_PAGES_PER_REFRESH:
                self._bookings_next_path = next_path
                self._bookings_next_page = next_num
                return

        self._last_bookings_refresh_at = self.a.now
        self._bookings_refresh_needed = False
        self._bookings_next_path = None
        self._bookings_next_page = None
        self._bookings_seen_sigs.clear()

    def _apply_booking_patch(self, booking_id: str, patch: dict[str, Any]) -> None:
        self.overrides.setdefault(booking_id, {}).update(patch)
        self.book.setdefault(booking_id, {'booking_id': patch.get('booking_id', booking_id)}).update(patch)
        self._mark_dirty_state()

    def event(self, e: dict[str, Any]) -> None:
        """Process a single hotel event deterministically."""
        etype = str(e.get('type') or '')
        d = e.get('data') if isinstance(e.get('data'), dict) else {}
        raw_bid = d.get('booking_id')
        bid = str(raw_bid) if raw_bid is not None else None
        at_parsed = parse_minutes(e.get('occurred_at'))
        at = at_parsed if at_parsed is not None else self.a.now

        if etype in ('booking.created', 'booking.changed'):
            if bid is not None:
                if isinstance(d.get('booking'), dict):
                    patch = d['booking']
                elif isinstance(d.get('changes'), dict):
                    patch = d['changes']
                else:
                    patch = d
                clean_patch = dict(patch)
                if 'booking_id' not in clean_patch and 'booking_id' not in self.book.get(bid, {}):
                    clean_patch['booking_id'] = raw_bid
                if etype == 'booking.created':
                    self.expired_wait.discard(bid)
                self._apply_booking_patch(bid, clean_patch)
                self.logger.info('Event %s for booking %s: %s', etype, bid, clean_patch)

        elif etype == 'booking.cancelled':
            if bid is not None:
                self.wait.pop(bid, None)
                self._apply_booking_patch(bid, {'status': 'cancelled'})
                self.logger.info('Booking %s cancelled; removed from waiting queue', bid)

        elif etype in ('guest.left', 'guest.departed', 'booking.no_show'):
            if bid is not None:
                self.wait.pop(bid, None)
                self.expired_wait.add(bid)
                self._apply_booking_patch(bid, {'status': 'left'})
                self.logger.info('Guest left / no-show (%s): booking %s removed from waiting queue', etype, bid)

        elif etype == 'guest.arrived':
            if bid is not None:
                # Merge any booking metadata attached directly to arrival event
                arrival_meta = {
                    k: d[k] for k in ('room_type', 'step_free', 'comment', 'guest_name') if k in d and d[k] is not None
                }
                if arrival_meta:
                    self._apply_booking_patch(bid, arrival_meta)
                status = str(self.book.get(bid, {}).get('status') or '').lower()
                if (
                    bid not in self.expired_wait
                    and status not in ('cancelled', 'checked_out', 'left', 'departed', 'no_show')
                    and bid not in self.assigned
                ):
                    self.wait.setdefault(bid, at)
                    if not self.book.get(bid, {}).get('room_type'):
                        self._bookings_refresh_needed = True
                    self.logger.info('Guest arrived: booking %s (waiting since %s)', bid, format_hotel_time(self.wait[bid]))
                self._mark_dirty_state()

        elif etype == 'guest.checked_out':
            room_id = str(d['room']) if d.get('room') is not None else self.assigned.get(bid or '')
            if bid is not None:
                self.wait.pop(bid, None)
                self.assigned.pop(bid, None)
                self.pending_relocations.pop(bid, None)
                self._apply_booking_patch(bid, {'status': 'checked_out', 'room': None})
            if room_id:
                self.dirty.setdefault(str(room_id), at)
                self._prev_occupied_rooms.pop(str(room_id), None)
            self.logger.info('Guest checked out: booking=%s room=%s', bid, room_id)
            self._mark_dirty_state()

        elif etype == 'message.received':
            raw_mid = d['message_id']
            mid = str(raw_mid)
            if mid not in self.replied and mid not in self.messages:
                text = str(d.get('text') or '')
                internal_topics = classify_detailed(text)
                topics = map_to_allowed_topics(internal_topics)
                escalate = should_escalate(topics)
                if 'accessibility' in internal_topics and bid:
                    self._apply_booking_patch(bid, {'step_free': True})
                if bid and bid not in self.assigned:
                    msg_req = analyze_booking({'room_type': 'single', 'comment': text})
                    has_room_pref = (
                        msg_req.step_free
                        or msg_req.required_floor is not None
                        or bool(msg_req.excluded_floors)
                        or bool(msg_req.preferred_floors)
                        or msg_req.prefer_quiet
                        or msg_req.min_rank > 1
                    )
                    if 'room_upgrade_request' in internal_topics or has_room_pref:
                        prev_c = str(self.book.get(bid, {}).get('comment') or '').strip()
                        merged_c = f'{prev_c}; {text}'.strip('; ') if prev_c else text
                        patch: dict[str, Any] = {'comment': merged_c}
                        if msg_req.step_free:
                            patch['step_free'] = True
                        self._apply_booking_patch(bid, patch)
                self.messages[mid] = MessageTask(
                    message_id=mid,
                    raw_message_id=raw_mid,
                    booking_id=bid or '',
                    text=text,
                    received_at=at,
                    topics=topics,
                    internal_topics=internal_topics,
                    escalate=escalate,
                )
                text_preview = re.sub(r'\s+', ' ', text).strip()[:160]
                self.logger.info(
                    'Message %s from booking %s topics=%s (internal=%s) escalate=%s text=%r',
                    mid,
                    bid,
                    topics,
                    internal_topics,
                    escalate,
                    text_preview,
                )
                self._mark_dirty_state()

        elif etype == 'cleaning.finished':
            room_id = str(d.get('room') or '')
            if room_id:
                self.dirty.pop(room_id, None)
                self.clean_busy.pop(room_id, None)
                self.urgent_clean_rooms.pop(room_id, None)
                self._warned_clean_sla.discard(room_id)
                self.logger.info('Cleaning finished: room %s is now clean', room_id)
                self._mark_dirty_state()

        elif etype == 'repair.finished':
            room_id = str(d.get('room') or '')
            if self.repair_busy and (not room_id or str(self.repair_busy.get('room')) == room_id):
                self.logger.info('Repair finished: room %s', self.repair_busy.get('room'))
                self.repair_busy = None
                self._warned_repair_sla.discard(room_id)
                self._mark_dirty_state()

        elif etype == 'notice':
            self._handle_notice_event(e, d, at)

        else:
            self.logger.info('Unhandled event type %r: %s', etype, d)

    def _poll_events(self) -> int:
        """Paginate through /events?after=<cursor> safely until caught up. Returns number of newly applied events."""
        applied_count = 0
        for _ in range(MAX_EVENT_PAGES_PER_TICK):
            prev_cursor = self.cursor
            page = self.a.get(f'/events?after={self.cursor}')
            events = rows(page, 'events')
            self._log_schema_once('/events', page, events)
            for e in events:
                eid = str(e['event_id'])
                if self.first_event_id is None:
                    self.first_event_id = eid
                    self.first_event_hash = _hash_event(e)
                    self._mark_dirty_state()
                if eid not in self.seen:
                    self.event(e)
                    self.seen.add(eid)
                    applied_count += 1
                    self._mark_dirty_state()

            raw_next = page.get('next', page.get('next_cursor'))
            has_more = page.get('has_more')

            if raw_next is not None and raw_next != prev_cursor:
                self.cursor = raw_next
                self._mark_dirty_state()
            elif events:
                last_id = events[-1].get('event_id')
                if last_id is not None and last_id != prev_cursor:
                    self.cursor = last_id
                    self._mark_dirty_state()

            if not events:
                break
            if has_more is False:
                break
            if raw_next is None and has_more is not True:
                break
            if self.cursor == prev_cursor:
                break
        return applied_count

    # -----------------------------------------------------------------------
    # Flexible Notice Handling
    # -----------------------------------------------------------------------

    def _handle_notice_event(self, e: dict[str, Any], d: dict[str, Any], at: int) -> None:
        text = str(d.get('text') or d.get('message') or d)
        nid = str(d.get('notice_id') or e.get('event_id') or hashlib.sha1(f'{at}:{text}'.encode()).hexdigest()[:10])
        if nid in self.notices:
            return

        deadline = parse_notice_deadline(d, text, at)
        all_room_ids = [str(r['room']) for r in self.last_rooms if r.get('room') is not None]
        affected_rooms = extract_rooms_and_floors(text, all_room_ids)
        t = text.lower()

        category = 'unknown'
        auto_handled = False
        status = 'manual_required'
        summary = 'Unknown notice; requires operator review'

        # Scenario 1: Room or floor restored / back in service
        if re.search(r'\b(?:back\s+in\s+service|reopened|restored|available\s+again|cleared|resolved)\b', t) and affected_rooms:
            category = 'room_restored'
            self.auto_blocked -= set(affected_rooms)
            self.no_clean_rooms -= set(affected_rooms)
            for rid in affected_rooms:
                self.temp_room_blocks_until.pop(rid, None)
                self.reserved_rooms.pop(rid, None)
                self.urgent_clean_rooms.pop(rid, None)
            for rec in self.notices.values():
                if rec.category in ('room_blocked', 'inspection_hold') and set(rec.affected_rooms) & set(affected_rooms):
                    rec.status = 'resolved'
            auto_handled = True
            status = 'resolved'
            summary = f'Unblocked restored rooms: {", ".join(affected_rooms)}'

        # Scenario 1b: Hold / reserve specific room for a booking
        elif re.search(r'\b(?:hold|reserve|keep)\b', t) and affected_rooms and not re.search(r'\b(?:inspect\w*|audit|empty\s+and\s+clean|vacant\s+and\s+clean|clean\s+and\s+empty)\b', t):
            target_bid = None
            for cand in re.findall(r'\b([A-Za-z]+\d+)\b', text):
                target_bid = cand
                break
            if target_bid:
                category = 'room_reserved'
                for rid in affected_rooms:
                    self.reserved_rooms[rid] = target_bid
                auto_handled = True
                status = 'resolved'
                summary = f'Reserved rooms {", ".join(affected_rooms)} for booking {target_bid}'

        # Scenario 1c: Inspection / audit / keep-empty-and-clean notice (must stay empty AND clean until deadline + holding duration)
        elif (
            re.search(
                r'\b(?:inspect\w*|audit|safety\s+check|fire\s+marshal|health\s+check|'
                r'empty\s+and\s+clean|clean\s+and\s+empty|vacant\s+and\s+clean|clean\s+and\s+vacant|'
                r'must\s+be\s+clean|keep\s+.*\s+(?:empty|vacant))\b',
                t,
            )
            and affected_rooms
        ):
            category = 'inspection_hold'
            auto_handled = True
            clean_dl = deadline if deadline is not None else add_hotel_minutes(at, 60)
            hold_until = parse_notice_hold_until(d, text, at, deadline, default_hold_min=30)
            if hold_until is None:
                hold_until = add_hotel_minutes(clean_dl, 30)

            self.auto_blocked.update(affected_rooms)
            self.no_clean_rooms -= set(affected_rooms)
            for rid in affected_rooms:
                self.temp_room_blocks_until[rid] = hold_until
                self.urgent_clean_rooms[rid] = clean_dl

            actions = [
                f'Inspection hold on {", ".join(affected_rooms)} (clean by {format_hotel_time(clean_dl)}, empty until {format_hotel_time(hold_until)})'
            ]
            occupied_affected = [
                r for r in self.last_rooms if str(r.get('room')) in affected_rooms and r.get('occupied_by')
            ]
            for occ_room in occupied_affected:
                occ_bid = str(occ_room['occupied_by'])
                occ_rid = str(occ_room['room'])
                self.pending_relocations[occ_bid] = RelocationTask(
                    booking_id=occ_bid,
                    from_room=occ_rid,
                    notice_id=nid,
                    reported_at=at,
                    deadline_at=clean_dl,
                    reason=text[:120],
                )
                actions.append(f'scheduled relocation for {occ_bid} from {occ_rid}')

            still_dirty = [
                str(r['room'])
                for r in self.last_rooms
                if str(r.get('room')) in affected_rooms and not r.get('clean')
            ]
            status = 'monitoring' if (occupied_affected or still_dirty or hold_until is not None) else 'resolved'
            summary = '; '.join(actions)

        # Scenario 2: Room or floor out of service / closed / blocked / outage / hazard
        elif (
            re.search(
                r'\b(?:out\s+of\s+service|out\s+of\s+order|closed|unavailable|block\w*|quarantin\w*|'
                r'shut\s*off|power\s+outage|no\s+power|water\s+out|evacuat\w*|relocat\w*|move\s+guest\w*|'
                r'uninhabitab\w*|flood\w*|gas\s+leak|hazard\w*|do\s+not\s+assign)\b',
                t,
            )
            and affected_rooms
        ):
            category = 'room_blocked'
            self.auto_blocked.update(affected_rooms)
            auto_handled = True
            expires_at = deadline if (deadline is not None and re.search(r'\b(?:until|for\s+\d+|reopen)\b', t)) else None
            if expires_at is not None:
                for rid in affected_rooms:
                    self.temp_room_blocks_until[rid] = expires_at
            needs_relocate = bool(
                re.search(
                    r'\b(?:evacuat\w*|relocat\w*|move\s+guest\w*|uninhabitab\w*|flood\w*|gas|unsafe|hazard\w*|'
                    r'out\s+of\s+service|closed|unavailable|no\s+power|no\s+water)\b',
                    t,
                )
            )
            actions = [f'Blocked rooms: {", ".join(affected_rooms)}']

            # If repair needed, ensure repair queued
            if re.search(r'\b(?:leak\w*|plumbing|repair|fault\w*|broken|flood\w*|heating|ac|air\s*condition|electrical)\b', t):
                for rid in affected_rooms:
                    if rid not in self.repairs and not (self.repair_busy and str(self.repair_busy.get('room')) == rid):
                        room_obj = next((r for r in self.last_rooms if str(r.get('room')) == rid), None)
                        raw_rm = room_obj['room'] if room_obj is not None else (int(rid) if rid.isdigit() else rid)
                        self.repairs[rid] = RepairTask(
                            room=rid, raw_room=raw_rm, reported_at=at, reason=f'notice:{nid}', urgent=True
                        )
                        actions.append(f'queued repair for {rid}')

            if re.search(r'\b(?:clean\w*|sanitiz\w*|deep\s+clean|housekeeping)\b', t):
                clean_dl = deadline if deadline is not None else add_hotel_minutes(at, 60)
                self.no_clean_rooms -= set(affected_rooms)
                for rid in affected_rooms:
                    self.urgent_clean_rooms[rid] = clean_dl
                actions.append(f'prioritized cleaning by {format_hotel_time(clean_dl)}')
            else:
                self.no_clean_rooms.update(affected_rooms)

            # Check if any affected room is currently occupied
            occupied_affected = [
                r for r in self.last_rooms if str(r.get('room')) in affected_rooms and r.get('occupied_by')
            ]
            if occupied_affected and needs_relocate:
                for occ_room in occupied_affected:
                    occ_bid = str(occ_room['occupied_by'])
                    occ_rid = str(occ_room['room'])
                    self.pending_relocations[occ_bid] = RelocationTask(
                        booking_id=occ_bid,
                        from_room=occ_rid,
                        notice_id=nid,
                        reported_at=at,
                        deadline_at=deadline,
                        reason=text[:120],
                    )
                    actions.append(f'scheduled relocation for {occ_bid} from {occ_rid}')
                status = 'monitoring'
            elif occupied_affected:
                status = 'monitoring'
                actions.append(
                    f'occupied rooms affected ({", ".join(str(r["room"]) for r in occupied_affected)}) - review relocation'
                )
            else:
                status = 'resolved'
            summary = '; '.join(actions)

        # Scenario 2b: Urgent notice-driven cleaning for specific rooms (without blocking)
        elif re.search(r'\b(?:clean\w*|sanitiz\w*|deep\s+clean|turn\s*around)\b', t) and affected_rooms:
            category = 'notice_clean'
            clean_dl = deadline if deadline is not None else add_hotel_minutes(at, 60)
            for rid in affected_rooms:
                self.urgent_clean_rooms[rid] = clean_dl
            auto_handled = True
            status = 'resolved'
            summary = f'Prioritized cleaning for {", ".join(affected_rooms)} by {format_hotel_time(clean_dl)}'

        # Scenario 3: Cleaner capacity reduction / pause / restore
        elif re.search(r'\b(?:cleaner|cleaners|housekeeping)\b', t):
            if re.search(r'\b(?:back|restored|normal|2\s+cleaners\s+available|resumed)\b', t):
                category = 'cleaner_restored'
                self.max_cleaners = DEFAULT_MAX_CLEANERS
                self.cleaners_paused_until = None
                auto_handled = True
                status = 'resolved'
                summary = f'Restored max_cleaners to {DEFAULT_MAX_CLEANERS}'
            elif re.search(r'\bonly\s+1\s+cleaner|one\s+cleaner|1\s+cleaner\b', t):
                category = 'cleaner_capacity'
                self.max_cleaners = 1
                auto_handled = True
                status = 'monitoring'
                summary = 'Reduced max_cleaners to 1 per notice'
            elif re.search(r'\b(?:no\s+cleaners|unavailable|sick|paused|stopped)\b', t):
                category = 'cleaner_paused'
                self.max_cleaners = 0
                self.cleaners_paused_until = deadline
                auto_handled = True
                status = 'monitoring'
                summary = f'Paused cleaning (max_cleaners=0) until {format_hotel_time(deadline)}'

        # Scenario 4: Repair person pause / restore
        elif re.search(r'\b(?:repair|maintenance|technician|plumber|electrician)\b', t):
            if re.search(r'\b(?:back|restored|available\s+again|resumed)\b', t):
                category = 'repair_restored'
                self.repairs_paused_until = None
                auto_handled = True
                status = 'resolved'
                summary = 'Resumed repair dispatches'
            elif re.search(r'\b(?:unavailable|paused|delayed|away)\b', t) and deadline is not None:
                category = 'repair_paused'
                self.repairs_paused_until = deadline
                auto_handled = True
                status = 'monitoring'
                summary = f'Paused repair dispatches until {format_hotel_time(deadline)}'
            elif affected_rooms:
                category = 'repair_request'
                for rid in affected_rooms:
                    if rid not in self.repairs and not (self.repair_busy and str(self.repair_busy.get('room')) == rid):
                        room_obj = next((r for r in self.last_rooms if str(r.get('room')) == rid), None)
                        raw_rm = room_obj['room'] if room_obj is not None else (int(rid) if rid.isdigit() else rid)
                        self.repairs[rid] = RepairTask(
                            room=rid, raw_room=raw_rm, reported_at=at, reason=f'notice:{nid}', urgent=True
                        )
                auto_handled = True
                status = 'resolved'
                summary = f'Queued repairs for rooms: {", ".join(affected_rooms)}'

        rec = NoticeRecord(
            notice_id=nid,
            text=text,
            occurred_at=at,
            deadline_at=deadline,
            category=category,
            auto_handled=auto_handled,
            status=status,
            action_summary=summary,
            affected_rooms=affected_rooms,
            expires_at=deadline if category == 'room_blocked' and re.search(r'\b(?:until|for\s+\d+|reopen)\b', t) else None,
        )
        self.notices[nid] = rec
        self._mark_dirty_state()

        if status == 'manual_required':
            self._emit_notice_alert(rec)
        else:
            self.logger.warning('NOTICE [%s] (%s): %s -> %s', nid, format_hotel_time(deadline), text, summary)
        self._append_notice_file(rec)

    def _emit_notice_alert(self, rec: NoticeRecord) -> None:
        print('\a', end='', flush=True)
        self.logger.error(
            '\n==================== URGENT MANUAL NOTICE ====================\n'
            'Notice ID : %s\n'
            'Deadline  : %s\n'
            'Text      : %s\n'
            'Action    : %s\n'
            'Commands  : ack %s | block <room> | unblock <room> | assign <booking> <room>\n'
            '==============================================================',
            rec.notice_id,
            format_hotel_time(rec.deadline_at),
            rec.text,
            rec.action_summary,
            rec.notice_id,
        )

    def _append_notice_file(self, rec: NoticeRecord) -> None:
        if not self.notice_file:
            return
        try:
            with open(self.notice_file, 'a', encoding='utf-8') as f:
                f.write(
                    f'[{format_hotel_time(rec.occurred_at)}] id={rec.notice_id} '
                    f'status={rec.status} deadline={format_hotel_time(rec.deadline_at)} '
                    f'category={rec.category} text={rec.text!r} action={rec.action_summary!r}\n'
                )
        except OSError as exc:
            self.logger.warning('Failed writing %s: %s', self.notice_file, exc)

    def _check_notice_deadlines(self) -> None:
        now = self.a.now
        for rid, exp in list(self.temp_room_blocks_until.items()):
            if elapsed_minutes(exp, now) < 720:
                self.auto_blocked.discard(rid)
                self.no_clean_rooms.discard(rid)
                self.urgent_clean_rooms.pop(rid, None)
                self.temp_room_blocks_until.pop(rid, None)
                for rec in self.notices.values():
                    if rec.category in ('room_blocked', 'inspection_hold') and rid in rec.affected_rooms:
                        if not any(r in self.temp_room_blocks_until for r in rec.affected_rooms):
                            rec.status = 'resolved'
                self.logger.info('Temporary restriction / hold expired for room %s at %s; unblocked', rid, format_hotel_time(now))
                self._mark_dirty_state()

        if self.cleaners_paused_until is not None and elapsed_minutes(self.cleaners_paused_until, now) < 720:
            # Passed resume time
            self.max_cleaners = DEFAULT_MAX_CLEANERS
            self.cleaners_paused_until = None
            self.logger.info('Cleaner pause deadline reached; restored max_cleaners=%d', self.max_cleaners)
            self._mark_dirty_state()

        if self.repairs_paused_until is not None and elapsed_minutes(self.repairs_paused_until, now) < 720:
            self.repairs_paused_until = None
            self.logger.info('Repair pause deadline reached; resumed repair dispatches')
            self._mark_dirty_state()

        for rec in self.notices.values():
            if rec.status != 'manual_required' or rec.deadline_at is None:
                continue
            rem = (rec.deadline_at - now) % 1440
            if rem <= 15 or rem > 1380:
                if rec.last_alerted_at is None or elapsed_minutes(rec.last_alerted_at, now) >= 10:
                    rec.last_alerted_at = now
                    self._emit_notice_alert(rec)

    # -----------------------------------------------------------------------
    # Safe Action Execution & Reconciliation
    # -----------------------------------------------------------------------

    @staticmethod
    def _make_action_key(path: str, body: dict[str, Any]) -> str | None:
        if path == '/assign' and body.get('booking_id') is not None:
            return f'assign:{body["booking_id"]}'
        if path == '/clean' and body.get('room') is not None:
            return f'clean:{body["room"]}'
        if path == '/repair' and body.get('room') is not None:
            return f'repair:{body["room"]}'
        if path == '/reply' and body.get('message_id') is not None:
            return f'reply:{body["message_id"]}'
        return None

    def _execute_post(self, path: str, body: dict[str, Any], reason: str) -> PostResult:
        """Execute a POST request safely, tracking uncertain outcomes individually without halting."""
        res = self.a.post(path, body)
        akey = self._make_action_key(path, body)

        if res.ok:
            if akey and akey in self.uncertain_actions:
                self.uncertain_actions.pop(akey, None)
                self._mark_dirty_state()
            self.logger.info('ACTION %s %s (%s)', path, body, reason)
        elif res.uncertain or res.transient:
            if akey:
                self.uncertain_actions[akey] = {
                    'path': path,
                    'body': body,
                    'reason': reason,
                    'hotel_time': self.a.now,
                    'status_code': res.status_code,
                    'error': res.error_detail,
                    'uncertain': bool(res.uncertain),
                    'polls_seen': 0,
                }
                self._mark_dirty_state()
            self.logger.warning(
                'UNCERTAIN/TRANSIENT POST %s %s -> status=%s uncertain=%s (%s); tracked as %s (%s)',
                path,
                body,
                res.status_code,
                res.uncertain,
                reason,
                akey,
                res.error_detail,
            )
        else:
            self.logger.warning('REJECTED %s %s -> HTTP %s: %s', path, body, res.status_code, res.error_detail)
        return res

    def _reconcile_uncertain_actions(self, rooms: list[dict[str, Any]]) -> None:
        """Reconcile tracked uncertain POSTs against fresh /rooms and /events without blocking unrelated work."""
        if not self.uncertain_actions:
            return
        room_by_id = {str(r.get('room')): r for r in rooms if r.get('room') is not None}
        for akey, rec in list(self.uncertain_actions.items()):
            path = str(rec.get('path') or '')
            body = rec.get('body') if isinstance(rec.get('body'), dict) else {}
            polls_seen = int(rec.get('polls_seen', 0)) + 1
            rec['polls_seen'] = polls_seen

            if path == '/assign':
                bid = str(body.get('booking_id') or '')
                occ_room = next((r for r in rooms if str(r.get('occupied_by')) == bid), None)
                if occ_room is not None:
                    self.assigned[bid] = str(occ_room['room'])
                    self.wait.pop(bid, None)
                    self.uncertain_actions.pop(akey, None)
                    self.logger.info('Reconciled uncertain %s: confirmed room %s occupied by %s', akey, occ_room['room'], bid)
                    self._mark_dirty_state()
                    continue
                if polls_seen >= 1:
                    self.uncertain_actions.pop(akey, None)
                    self.logger.info('Reconciled uncertain %s: not applied in /rooms; safe to retry if still waiting', akey)
                    self._mark_dirty_state()
                    continue

            elif path == '/clean':
                rid = str(body.get('room') or '')
                r_obj = room_by_id.get(rid)
                if r_obj and (r_obj.get('cleaner_inside') or r_obj.get('clean')):
                    self.uncertain_actions.pop(akey, None)
                    self.logger.info('Reconciled uncertain %s: room %s cleaning/clean confirmed', akey, rid)
                    self._mark_dirty_state()
                    continue
                if polls_seen >= 1:
                    self.uncertain_actions.pop(akey, None)
                    self.logger.info('Reconciled uncertain %s: cleaner not inside room %s; safe to dispatch', akey, rid)
                    self._mark_dirty_state()
                    continue

            elif path == '/repair':
                rid = str(body.get('room') or '')
                if rid not in self.repairs:
                    self.uncertain_actions.pop(akey, None)
                    self._mark_dirty_state()
                    continue
                if not rec.get('uncertain'):
                    if polls_seen >= 1:
                        self.uncertain_actions.pop(akey, None)
                        self.logger.info('Reconciled transient %s: 503/429 did not execute; safe to dispatch', akey)
                        self._mark_dirty_state()
                        continue
                else:
                    # Mid-flight uncertain POST /repair: do not assume idempotency.
                    # Wait for repair.finished or full repair window (50m) before assuming unstarted.
                    started_at = int(rec.get('hotel_time', self.a.now))
                    if elapsed_minutes(started_at, self.a.now) >= REPAIR_DURATION_MIN + 5:
                        self.uncertain_actions.pop(akey, None)
                        self.logger.warning(
                            'Reconciled uncertain %s: no repair.finished after %dm; releasing repair lock',
                            akey,
                            REPAIR_DURATION_MIN + 5,
                        )
                        self._mark_dirty_state()
                        continue

            elif path == '/reply':
                mid = str(body.get('message_id') or '')
                if mid in self.replied:
                    self.uncertain_actions.pop(akey, None)
                    self._mark_dirty_state()
                    continue
                if not rec.get('uncertain'):
                    if polls_seen >= 1:
                        self.uncertain_actions.pop(akey, None)
                        self.logger.info('Reconciled transient %s: 503/429 did not send reply; safe to retry', akey)
                        self._mark_dirty_state()
                        continue
                else:
                    # Mid-flight uncertain POST /reply: cannot verify server state without assuming idempotency.
                    # Hold this message for operator inspection so no duplicate reply is blindly sent.
                    task = self.messages.get(mid)
                    if task is not None:
                        task.uncertain_hold = True
                        task.last_error = str(rec.get('error') or 'uncertain mid-flight POST /reply')
                    self.uncertain_actions.pop(akey, None)
                    self.logger.error(
                        'UNCERTAIN MID-FLIGHT /reply for %s (%s): held without blind retry to avoid duplicate reply; '
                        'use "reply %s <text>" if unconfirmed.',
                        mid,
                        task.last_error if task else '',
                        mid,
                    )
                    self._mark_dirty_state()
                    continue

            self._mark_dirty_state()

    def _reconcile_rooms(self, rooms: list[dict[str, Any]]) -> None:
        """Synchronize local tracking with authoritative /rooms snapshot."""
        now = self.a.now
        current_occupied: dict[str, str] = {}

        for r in rooms:
            rid = str(r.get('room') or '')
            if not rid:
                continue
            occ = r.get('occupied_by')
            if occ:
                occ_bid = str(occ)
                current_occupied[rid] = occ_bid
                self.assigned[occ_bid] = rid
                if occ_bid in self.wait:
                    self.wait.pop(occ_bid, None)
                    self._mark_dirty_state()
            if r.get('clean'):
                self.dirty.pop(rid, None)
                self.clean_busy.pop(rid, None)
                self._warned_clean_sla.discard(rid)
            else:
                if not occ and rid not in self.dirty:
                    self.dirty[rid] = now
                    self._mark_dirty_state()
                if not r.get('cleaner_inside'):
                    self.clean_busy.pop(rid, None)
                elif rid not in self.clean_busy:
                    self.clean_busy[rid] = now

        # Detect rooms that became vacant & dirty even if guest.checked_out hasn't been seen yet
        for old_rid in list(self._prev_occupied_rooms):
            if old_rid not in current_occupied:
                room_obj = next((x for x in rooms if str(x.get('room')) == old_rid), None)
                if room_obj and not room_obj.get('clean'):
                    self.dirty.setdefault(old_rid, now)

        self._prev_occupied_rooms = current_occupied

    # -----------------------------------------------------------------------
    # Priority Queues: Messages, Allocation, Repairs, Cleaning
    # -----------------------------------------------------------------------

    def _process_messages(self, rooms: list[dict[str, Any]], safety_only: bool = False) -> None:
        """Reply to queued messages sorted by SLA deadline urgency."""
        now = self.a.now

        def msg_sort_key(item: tuple[str, MessageTask]) -> tuple[int, int, int, str]:
            _, task = item
            sla = MSG_SAFETY_SLA_MIN if 'safety' in task.topics else MSG_NORMAL_SLA_MIN
            rem = remaining_minutes(task.received_at, now, sla)
            return (rem, 0 if 'safety' in task.topics else 1, task.received_at, task.message_id)

        for mid, task in sorted(list(self.messages.items()), key=msg_sort_key):
            if task.dead_letter or task.uncertain_hold:
                continue
            if safety_only and 'safety' not in task.topics:
                continue
            if mid in self.replied:
                self.messages.pop(mid, None)
                continue
            if f'reply:{mid}' in self.uncertain_actions:
                continue

            if 'room_problem' in (task.internal_topics or task.topics):
                room = self._booking_room(task.booking_id, rooms) if task.booking_id else None
                if room is None:
                    room_m = re.search(r'\b([1-4]0[1-5])\b', task.text)
                    if room_m:
                        room = room_m.group(1)
                if room is not None and room not in self.repairs:
                    if not (self.repair_busy and str(self.repair_busy.get('room')) == room):
                        room_obj = next((r for r in rooms if str(r.get('room')) == room), None)
                        is_occupied = bool(room_obj and room_obj.get('occupied_by'))
                        raw_rm = room_obj['room'] if room_obj is not None else (int(room) if room.isdigit() else room)
                        self.repairs[room] = RepairTask(
                            room=room,
                            raw_room=raw_rm,
                            reported_at=task.received_at,
                            reason=f'message:{mid}',
                            urgent='safety' in task.topics,
                            occupied_when_reported=is_occupied,
                        )
                        self.logger.info('Queued repair for room %s from message %s', room, mid)
                        self._mark_dirty_state()

            room_for_reply = self._booking_room(task.booking_id, rooms) if task.booking_id else None
            booking_obj = self.book.get(task.booking_id) if task.booking_id else None
            text = compose_reply(
                task.internal_topics or task.topics,
                task.text,
                booking=booking_obj,
                room=room_for_reply,
            )
            allowed_topics = map_to_allowed_topics(task.topics)
            escalate = should_escalate(allowed_topics)
            raw_mid = task.raw_message_id if task.raw_message_id is not None else task.message_id
            payload = {
                'message_id': raw_mid,
                'text': text,
                'topics': allowed_topics,
                'escalate': escalate,
            }
            sla = MSG_SAFETY_SLA_MIN if 'safety' in task.topics else MSG_NORMAL_SLA_MIN
            rem = remaining_minutes(task.received_at, now, sla)
            res = self._execute_post('/reply', payload, f'topics={task.topics}, sla_rem={rem}m')
            if res.ok:
                self.replied.add(mid)
                self.messages.pop(mid, None)
                self._mark_dirty_state()
            elif res.permanent_reject:
                if res.status_code == 409 and 'already' in res.error_detail.lower():
                    self.replied.add(mid)
                    self.messages.pop(mid, None)
                    self._mark_dirty_state()
                    continue
                task.attempts += 1
                task.last_error = res.error_detail
                if task.attempts >= 3:
                    task.dead_letter = True
                    self.logger.error('Dead-lettering message %s after 3 permanent 4xx rejections: %s', mid, res.error_detail)
                self._mark_dirty_state()

    def _booking_room(self, booking_id: str, rooms: list[dict[str, Any]]) -> str | None:
        for r in rooms:
            if str(r.get('occupied_by')) == str(booking_id):
                return str(r['room'])
        if booking_id in self.assigned:
            return self.assigned[booking_id]
        room_val = self.book.get(booking_id, {}).get('room')
        return str(room_val) if room_val is not None else None

    def _unavailable_for_assignment(self, booking_id: str | None = None) -> set[str]:
        """Rooms with queued/active repairs, uncertain assign locks, or held for another booking cannot be assigned."""
        busy = set(self.repairs.keys())
        if self.repair_busy and self.repair_busy.get('room') is not None:
            busy.add(str(self.repair_busy['room']))
        for rid, holder in self.reserved_rooms.items():
            if booking_id is None or holder != booking_id:
                busy.add(rid)
        for akey, rec in self.uncertain_actions.items():
            if akey.startswith('assign:') and isinstance(rec.get('body'), dict) and rec['body'].get('room') is not None:
                busy.add(str(rec['body']['room']))
        return busy

    def _upcoming_floor_demand(
        self, exclude_booking_id: str | None = None
    ) -> tuple[dict[int, int], list[tuple[int, frozenset[int]]]]:
        """Collect upcoming unassigned demand for step-free floor-1 rooms and floor-constrained bookings."""
        sf_demand: dict[int, int] = {1: 0, 2: 0, 3: 0}
        floor_reqs: list[tuple[int, frozenset[int]]] = []
        seen_bids: set[str] = set()
        terminal_statuses = ('cancelled', 'checked_out', 'checked_in', 'left', 'departed', 'no_show')

        def consider(bid: str, b: dict[str, Any]) -> None:
            if bid == exclude_booking_id or bid in self.assigned or bid in self.expired_wait:
                return
            status = str(b.get('status') or '').lower()
            if status in terminal_statuses:
                return
            req = analyze_booking(b)
            if req.step_free:
                sf_demand[req.min_rank] = sf_demand.get(req.min_rank, 0) + 1
            elif req.required_floor is not None or req.excluded_floors:
                if req.required_floor is not None:
                    allowed = frozenset({req.required_floor})
                else:
                    allowed = frozenset(f for f in (1, 2, 3, 4) if f not in req.excluded_floors)
                if 0 < len(allowed) < 4:
                    floor_reqs.append((req.min_rank, allowed))

        for bid, b in self.book.items():
            seen_bids.add(bid)
            consider(bid, b)
        for bid in self.wait:
            if bid not in seen_bids:
                consider(bid, self.book.get(bid, {}))
        return sf_demand, floor_reqs

    def _upcoming_step_free_demand(self, exclude_booking_id: str | None = None) -> dict[int, int]:
        """Count unassigned active bookings (expected or waiting) needing floor 1 by min_rank."""
        sf_demand, _ = self._upcoming_floor_demand(exclude_booking_id=exclude_booking_id)
        return sf_demand

    def _choose_room(
        self,
        booking_id: str,
        booking: dict[str, Any],
        rooms: list[dict[str, Any]],
        step_free_demand: dict[int, int],
        floor_constraints: list[tuple[int, frozenset[int]]] | None = None,
    ) -> tuple[dict[str, Any] | None, str]:
        """Select optimal room: avoid upgrades, preserve scarce floor-1 and floor-constrained rooms, honor preferences."""
        req = analyze_booking(booking)
        unavailable = self._unavailable_for_assignment(booking_id=booking_id)
        candidates = [r for r in rooms if suitable(booking, r, self.blocked, unavailable)]
        if not candidates:
            return None, 'no suitable clean room available'

        free_clean_rooms = [
            r
            for r in rooms
            if str(r.get('room') or '') not in self.blocked
            and str(r.get('room') or '') not in unavailable
            and not r.get('occupied_by')
            and r.get('clean')
            and not r.get('cleaner_inside')
        ]

        # Count available clean floor-1 rooms per rank to detect accessible scarcity
        avail_floor1_by_rank: dict[int, int] = {1: 0, 2: 0, 3: 0}
        for r in free_clean_rooms:
            if infer_room_floor(r) == 1:
                rr = ROOM_RANK.get(infer_room_type(r), 0)
                if rr:
                    avail_floor1_by_rank[rr] = avail_floor1_by_rank.get(rr, 0) + 1

        # Group constrained-floor demand (e.g., "nothing above 2nd floor") by (min_rank, allowed_floors)
        constrained_pools: dict[tuple[int, frozenset[int]], tuple[int, int]] = {}
        if floor_constraints:
            counts: dict[tuple[int, frozenset[int]], int] = {}
            for min_rk, allowed in floor_constraints:
                counts[(min_rk, allowed)] = counts.get((min_rk, allowed), 0) + 1
            for key, needed_cnt in counts.items():
                min_rk, allowed = key
                # Count non-step-free-reserved (or all allowed) clean rooms matching min_rk & allowed floors
                matching_cnt = sum(
                    1
                    for r in free_clean_rooms
                    if infer_room_floor(r) in allowed
                    and ROOM_RANK.get(infer_room_type(r), 0) == min_rk
                    and not (
                        infer_room_floor(r) == 1
                        and step_free_demand.get(ROOM_RANK.get(infer_room_type(r), 0), 0) > 0
                    )
                )
                constrained_pools[key] = (needed_cnt, matching_cnt)

        def score(r: dict[str, Any]) -> tuple[int, int, int, int, int, int, int]:
            rid = str(r['room'])
            rtype = infer_room_type(r)
            rrank = ROOM_RANK[rtype]
            floor = infer_room_floor(r)
            upgrade_steps = rrank - req.min_rank

            # Protect accessible floor-1 rooms needed by upcoming step-free guests
            reserves_needed_f1 = 0
            if not req.step_free and floor == 1:
                needed = step_free_demand.get(rrank, 0)
                if avail_floor1_by_rank.get(rrank, 0) <= needed and needed > 0:
                    reserves_needed_f1 = 1

            # Protect scarce constrained-floor rooms (e.g. floor <= 2 singles needed by upcoming guests)
            reserves_needed_floor = 0
            if constrained_pools and req.required_floor is None and not req.excluded_floors and not req.step_free:
                for (c_rank, c_floors), (needed_cnt, matching_cnt) in constrained_pools.items():
                    if rrank == c_rank and floor in c_floors and matching_cnt <= needed_cnt:
                        reserves_needed_floor = 1
                        break

            non_sf_floor1_penalty = 1 if (floor == 1 and not req.step_free and req.required_floor != 1) else 0
            exact_room_miss = 0 if (req.preferred_room and rid == req.preferred_room) else 1

            pref_floor_penalty = 0
            if req.preferred_floors:
                pref_floor_penalty = (
                    req.preferred_floors.index(floor) if floor in req.preferred_floors else len(req.preferred_floors)
                )

            return (
                reserves_needed_f1,
                reserves_needed_floor,
                upgrade_steps,
                non_sf_floor1_penalty,
                exact_room_miss,
                pref_floor_penalty,
                int(rid) if rid.isdigit() else 9999,
            )

        candidates.sort(key=score)
        best = candidates[0]
        best_rank = ROOM_RANK[infer_room_type(best)]
        reason_parts = [f'room={best["room"]} ({infer_room_type(best)}, floor={infer_room_floor(best)})']
        if best_rank > req.min_rank:
            reason_parts.append(f'upgraded from {RANK_TO_TYPE.get(req.min_rank)}')
        if req.step_free:
            reason_parts.append('step-free')
        if req.notes:
            reason_parts.append(', '.join(req.notes))
        return best, '; '.join(reason_parts)

    def _process_relocations(self, rooms: list[dict[str, Any]]) -> None:
        """Retry pending emergency relocations ordered by notice deadline."""
        if not self.pending_relocations:
            return
        now = self.a.now

        def reloc_key(item: tuple[str, RelocationTask]) -> tuple[int, int, str]:
            bid, task = item
            dl = task.deadline_at if task.deadline_at is not None else add_hotel_minutes(task.reported_at, 60)
            rem = (dl - now) % 1440
            return (0 if rem <= 15 or rem > 1380 else 1, rem, bid)

        for bid, task in sorted(list(self.pending_relocations.items()), key=reloc_key):
            # Verify guest is still occupying the affected room
            occ_room = next((r for r in rooms if str(r.get('occupied_by')) == bid), None)
            if occ_room is None:
                self.pending_relocations.pop(bid, None)
                self._mark_dirty_state()
                continue
            current_rid = str(occ_room['room'])
            if current_rid not in self.blocked:
                self.pending_relocations.pop(bid, None)
                self._mark_dirty_state()
                continue
            if self._relocate_guest(bid, current_rid, rooms):
                self.pending_relocations.pop(bid, None)
                rec = self.notices.get(task.notice_id)
                if rec and not any(t.notice_id == task.notice_id for t in self.pending_relocations.values()):
                    rec.status = 'resolved'
                self._mark_dirty_state()

    def _process_arrivals(self, rooms: list[dict[str, Any]]) -> None:
        """Assign waiting guests promptly; drop guests who already left at >=30m; handle missing metadata safely."""
        now = self.a.now

        def wait_key(item: tuple[str, int]) -> tuple[int, int, int, str]:
            bid, arrived_at = item
            req = analyze_booking(self.book.get(bid, {}))
            rem = remaining_minutes(arrived_at, now, ARRIVAL_SLA_MIN)
            # Prioritize urgent SLA deadlines first, then step-free guests, then earliest arrival
            return (0 if rem <= 5 else 1, 0 if req.step_free else 1, arrived_at, bid)

        for bid, arrived_at in sorted(list(self.wait.items()), key=wait_key):
            if any(str(r.get('occupied_by')) == bid for r in rooms) or bid in self.assigned:
                self.wait.pop(bid, None)
                continue

            status = str(self.book.get(bid, {}).get('status') or '').lower()
            if bid in self.expired_wait or status in ('cancelled', 'checked_out', 'left', 'departed', 'no_show'):
                self.wait.pop(bid, None)
                continue

            elapsed = elapsed_minutes(arrived_at, now)
            if elapsed >= ARRIVAL_SLA_MIN:
                self.wait.pop(bid, None)
                self.expired_wait.add(bid)
                self._apply_booking_patch(bid, {'status': 'left'})
                if bid not in self._warned_wait_sla:
                    self._warned_wait_sla.add(bid)
                    self.logger.warning(
                        'GUEST LEFT (30m SLA EXPIRED): booking %s waited %dm (>= %dm); removed from queue and will not assign',
                        bid,
                        elapsed,
                        ARRIVAL_SLA_MIN,
                    )
                continue

            if f'assign:{bid}' in self.uncertain_actions:
                continue

            booking = self.book.get(bid, {'booking_id': bid})
            last_try = self._missing_type_refreshed.get(bid)
            if str(booking.get('room_type') or '').lower() not in ROOM_RANK and (
                last_try is None or elapsed_minutes(last_try, now) >= 2
            ):
                self._missing_type_refreshed[bid] = now
                self.logger.warning('Booking %s missing room_type on arrival; forcing /bookings refresh', bid)
                try:
                    self.refresh_bookings(force=True)
                except APITransientError as exc:
                    self.logger.warning('Forced /bookings refresh failed transiently (%s)', exc)
                booking = self.book.get(bid, {'booking_id': bid})

            # Safety net: if /bookings still lacks room_type after 10m, ONLY fall back to 'family'
            # (rank 3, highest tier — never assign double/single when booked room_type is unknown).
            effective_booking = booking
            fallback_note = ''
            if str(booking.get('room_type') or '').lower() not in ROOM_RANK and elapsed >= 10:
                effective_booking = {**booking, 'room_type': 'family'}
                fallback_note = f' [fallback_type=family after {elapsed}m missing room_type]'

            step_free_demand, floor_constraints = self._upcoming_floor_demand(exclude_booking_id=bid)
            choice, reason = self._choose_room(
                bid, effective_booking, rooms, step_free_demand, floor_constraints=floor_constraints
            )
            if not choice:
                continue

            raw_bid = booking.get('booking_id', bid)
            res = self._execute_post('/assign', {'booking_id': raw_bid, 'room': choice['room']}, reason + fallback_note)
            if res.ok:
                choice['occupied_by'] = raw_bid
                self.wait.pop(bid, None)
                self.assigned[bid] = str(choice['room'])
                self.reserved_rooms.pop(str(choice['room']), None)
                self._prev_occupied_rooms[str(choice['room'])] = bid
                self._apply_booking_patch(bid, {'room': choice['room']})

    def _relocate_guest(self, booking_id: str, current_room: str, rooms: list[dict[str, Any]]) -> bool:
        """Relocate an occupied guest ONLY when forced by an emergency notice."""
        booking = self.book.get(booking_id, {'booking_id': booking_id})
        step_free_demand, floor_constraints = self._upcoming_floor_demand(exclude_booking_id=booking_id)
        choice, reason = self._choose_room(
            booking_id, booking, rooms, step_free_demand, floor_constraints=floor_constraints
        )
        if not choice:
            return False
        raw_bid = booking.get('booking_id', booking_id)
        res = self._execute_post(
            '/assign',
            {'booking_id': raw_bid, 'room': choice['room']},
            f'emergency relocation from {current_room}: {reason}',
        )
        if res.ok:
            for r in rooms:
                if str(r.get('room')) == current_room:
                    r['occupied_by'] = None
            choice['occupied_by'] = raw_bid
            self.assigned[booking_id] = str(choice['room'])
            self._prev_occupied_rooms.pop(current_room, None)
            self._prev_occupied_rooms[str(choice['room'])] = booking_id
            self._apply_booking_patch(booking_id, {'room': choice['room']})
            return True
        return False

    def _process_repairs(self) -> None:
        """Dispatch at most 1 concurrent repair (45m duration, 120m SLA)."""
        if (
            self.repairs_paused_until is not None
            or self.repair_busy is not None
            or not self.repairs
            or any(k.startswith('repair:') for k in self.uncertain_actions)
            or time.monotonic() < self._repair_retry_after
        ):
            return

        now = self.a.now
        for rid, task in self.repairs.items():
            elapsed = elapsed_minutes(task.reported_at, now)
            if elapsed >= REPAIR_SLA_MIN and rid not in self._warned_repair_sla:
                self._warned_repair_sla.add(rid)
                self.logger.warning('REPAIR SLA BREACH: room %s waiting %dm', rid, elapsed)

        def repair_key(item: tuple[str, RepairTask]) -> tuple[int, int, int, str]:
            rid, task = item
            rem = remaining_minutes(task.reported_at, now, REPAIR_SLA_MIN)
            return (0 if task.urgent else 1, 0 if task.occupied_when_reported else 1, rem, rid)

        rid, task = min(self.repairs.items(), key=repair_key)
        room_arg: Any = task.raw_room if task.raw_room is not None else (int(rid) if rid.isdigit() else rid)
        res = self._execute_post('/repair', {'room': room_arg}, f'reason={task.reason}')
        if res.ok:
            self.repair_busy = {'room': rid, 'started_at': now}
            self.repairs.pop(rid, None)
            self._mark_dirty_state()
        elif res.permanent_reject and res.status_code == 409:
            # Repair technician already busy server-side (e.g. from prior 503): back off until repair.finished
            self._repair_retry_after = time.monotonic() + 5.0

    def _process_cleaning(self, rooms: list[dict[str, Any]]) -> None:
        """Dispatch up to max_cleaners concurrent cleaners, never cleaning occupied rooms."""
        if self.max_cleaners <= 0:
            return
        now = self.a.now
        active_cleaners = sum(1 for r in rooms if r.get('cleaner_inside'))
        free_slots = self.max_cleaners - active_cleaners
        if free_slots <= 0:
            return

        dirty_rooms = [
            r
            for r in rooms
            if not r.get('clean')
            and not r.get('occupied_by')
            and not r.get('cleaner_inside')
            and f'clean:{r.get("room")}' not in self.uncertain_actions
            and str(r.get('room')) not in self.no_clean_rooms
            and (str(r.get('room')) not in self.blocked or str(r.get('room')) in self.urgent_clean_rooms)
        ]
        if not dirty_rooms:
            return

        # Compute immediate demand from waiting guests, pending relocations, and upcoming expected arrivals (within 90m)
        demand_bids = list(self.wait.keys()) + list(self.pending_relocations.keys())
        waiting_reqs = []
        for bid in demand_bids:
            b = self.book.get(bid, {})
            if str(b.get('room_type') or '').lower() not in ROOM_RANK:
                b = {**b, 'room_type': 'family'}
            waiting_reqs.append(analyze_booking(b))
        waiting_step_free = any(req.step_free for req in waiting_reqs)
        waiting_ranks = {req.min_rank for req in waiting_reqs}
        upcoming_sf = self._upcoming_step_free_demand()

        soon_ranks: set[int] = set()
        for bid, b in self.book.items():
            st = str(b.get('status') or '').lower()
            if st in ('cancelled', 'checked_out', 'checked_in', 'left', 'departed', 'no_show') or bid in self.assigned:
                continue
            arr_m = parse_minutes(b.get('arrival_time'))
            if arr_m is not None and (arr_m - now) % 1440 <= 90:
                soon_ranks.add(analyze_booking(b).min_rank)

        for r in dirty_rooms:
            rid = str(r['room'])
            since = self.dirty.setdefault(rid, now)
            elapsed = elapsed_minutes(since, now)
            if elapsed >= CLEAN_SLA_MIN and rid not in self._warned_clean_sla:
                self._warned_clean_sla.add(rid)
                self.logger.warning('CLEANING SLA BREACH: room %s dirty for %dm', rid, elapsed)

        def clean_key(r: dict[str, Any]) -> tuple[int, int, int, int, int, int, int]:
            rid = str(r['room'])
            since = self.dirty.get(rid, now)
            rem = remaining_minutes(since, now, CLEAN_SLA_MIN)
            floor = infer_room_floor(r)
            rrank = ROOM_RANK.get(infer_room_type(r), 1)

            notice_urgent = 0 if rid in self.urgent_clean_rooms else 1
            sla_critical = 0 if rem <= 60 else 1
            helps_waiting_sf = 0 if (waiting_step_free and floor == 1) else 1
            helps_waiting_rank = 0 if any(rrank >= wr for wr in waiting_ranks) else 1
            helps_upcoming_sf = 0 if (floor == 1 and upcoming_sf.get(rrank, 0) > 0) else 1
            helps_soon_arrival = 0 if any(rrank >= sr for sr in soon_ranks) else 1

            return (notice_urgent, sla_critical, helps_waiting_sf, helps_waiting_rank, helps_upcoming_sf, helps_soon_arrival, rem)

        dirty_rooms.sort(key=clean_key)

        for r in dirty_rooms:
            if free_slots <= 0:
                break
            if r.get('occupied_by'):
                continue
            rid = str(r['room'])
            rem = remaining_minutes(self.dirty.get(rid, now), now, CLEAN_SLA_MIN)
            res = self._execute_post('/clean', {'room': r['room']}, f'sla_rem={rem}m')
            if res.ok:
                free_slots -= 1
                self.clean_busy[rid] = now
                r['cleaner_inside'] = True
                self._mark_dirty_state()

    # -----------------------------------------------------------------------
    # Operator Manual Intervention
    # -----------------------------------------------------------------------

    def _poll_command_file(self) -> None:
        if not self.commands_file or not os.path.exists(self.commands_file):
            return
        try:
            with open(self.commands_file, 'r', encoding='utf-8') as f:
                cmds = json.load(f)
            if isinstance(cmds, list):
                for item in cmds:
                    if isinstance(item, str) and item.strip():
                        self.command_queue.put(item.strip())
            os.remove(self.commands_file)
        except (OSError, json.JSONDecodeError) as exc:
            self.logger.warning('Failed reading %s: %s', self.commands_file, exc)

    def _process_commands(self, rooms: list[dict[str, Any]]) -> None:
        self._poll_command_file()
        while True:
            try:
                line = self.command_queue.get_nowait()
            except queue.Empty:
                break
            self._run_command(line, rooms)

    def _run_command(self, line: str, rooms: list[dict[str, Any]]) -> None:
        parts = line.strip().split()
        if not parts:
            return
        cmd = parts[0].lower()
        args = parts[1:]

        if cmd in ('status', 's'):
            self.print_status_summary(rooms, force=True)
        elif cmd == 'pause':
            self.paused = True
            self.logger.warning('OPERATOR: Automated actions PAUSED (still polling events)')
            self._mark_dirty_state()
        elif cmd == 'resume':
            self.paused = False
            self.logger.info('OPERATOR: Automated actions RESUMED')
            self._mark_dirty_state()
        elif cmd == 'block' and args:
            self.manual_blocked.add(args[0])
            self._save_manual_blocked()
            self.logger.info('OPERATOR: Blocked room %s', args[0])
        elif cmd == 'unblock' and args:
            self.manual_blocked.discard(args[0])
            self.auto_blocked.discard(args[0])
            self._save_manual_blocked()
            self._mark_dirty_state()
            self.logger.info('OPERATOR: Unblocked room %s', args[0])
        elif cmd == 'ack' and args:
            nid = args[0]
            if nid in self.notices:
                self.notices[nid].status = 'resolved'
                self._mark_dirty_state()
                self.logger.info('OPERATOR: Acknowledged notice %s', nid)
            else:
                self.logger.warning('OPERATOR: Notice %s not found', nid)
        elif cmd == 'assign' and len(args) >= 2:
            bid, rid = args[0], args[1]
            raw_bid = self.book.get(bid, {}).get('booking_id', bid)
            room_obj = next((r for r in rooms if str(r.get('room')) == rid), None)
            room_val: Any = room_obj['room'] if room_obj is not None else (int(rid) if rid.isdigit() else rid)
            res = self._execute_post('/assign', {'booking_id': raw_bid, 'room': room_val}, 'manual operator assign')
            if res.ok:
                self.wait.pop(bid, None)
                self.assigned[bid] = rid
                self._apply_booking_patch(bid, {'room': room_val})
        elif cmd == 'clean' and args:
            rid = args[0]
            room_obj = next((r for r in rooms if str(r.get('room')) == rid), None)
            room_val = room_obj['room'] if room_obj is not None else (int(rid) if rid.isdigit() else rid)
            if room_obj and room_obj.get('occupied_by'):
                self.logger.error('OPERATOR: Refusing to clean occupied room %s', rid)
            else:
                self._execute_post('/clean', {'room': room_val}, 'manual operator clean')
        elif cmd == 'repair' and args:
            rid = args[0]
            if rid not in self.repairs:
                room_obj = next((r for r in rooms if str(r.get('room')) == rid), None)
                raw_rm = room_obj['room'] if room_obj is not None else (int(rid) if rid.isdigit() else rid)
                self.repairs[rid] = RepairTask(
                    room=rid, raw_room=raw_rm, reported_at=self.a.now, reason='manual_operator', urgent=True
                )
                self._mark_dirty_state()
                self.logger.info('OPERATOR: Queued urgent repair for room %s', rid)
        elif cmd == 'reply' and len(args) >= 2:
            mid = args[0]
            text = ' '.join(args[1:])
            raw_mid = (
                self.messages[mid].raw_message_id
                if mid in self.messages and self.messages[mid].raw_message_id is not None
                else mid
            )
            res = self._execute_post(
                '/reply',
                {'message_id': raw_mid, 'text': text, 'topics': ['question'], 'escalate': False},
                'manual operator reply',
            )
            if res.ok:
                self.replied.add(mid)
                self.messages.pop(mid, None)
                self._mark_dirty_state()
        elif cmd == 'help':
            print(
                'Commands: status | pause | resume | block <room> | unblock <room> | '
                'assign <booking_id> <room> | clean <room> | repair <room> | reply <msg_id> <text> | ack <notice_id>'
            )
        else:
            self.logger.warning('OPERATOR: Unknown or incomplete command %r (type "help")', line)

    def print_status_summary(self, rooms: list[dict[str, Any]], force: bool = False) -> None:
        now = self.a.now
        if not force and self._last_summary_at is not None and elapsed_minutes(self._last_summary_at, now) < 30:
            return
        self._last_summary_at = now
        occupied = sum(1 for r in rooms if r.get('occupied_by'))
        clean_avail = sum(1 for r in rooms if r.get('clean') and not r.get('occupied_by') and not r.get('cleaner_inside'))
        cleaning_now = [str(r['room']) for r in rooms if r.get('cleaner_inside')]
        open_notices = [n.notice_id for n in self.notices.values() if n.status == 'manual_required']
        self.logger.info(
            'SUMMARY occupied=%d/%d clean_free=%d cleaning=%s dirty_q=%d wait_q=%d msg_q=%d repair_q=%d repair_busy=%s blocked=%s notices=%s paused=%s',
            occupied,
            len(rooms),
            clean_avail,
            cleaning_now,
            len(self.dirty),
            len(self.wait),
            len([m for m in self.messages.values() if not m.dead_letter]),
            len(self.repairs),
            self.repair_busy['room'] if self.repair_busy else None,
            sorted(self.blocked),
            open_notices,
            self.paused,
        )

    # -----------------------------------------------------------------------
    # Main Loop Tick
    # -----------------------------------------------------------------------

    def _verify_restored_run(self, status: dict[str, Any]) -> None:
        """Detect if persisted state came from an earlier practice/final run and reset cleanly if so."""
        if not self._needs_run_verification:
            live_run_id = _extract_run_id(status)
            if live_run_id and self.run_id is None:
                self.run_id = live_run_id
                self._mark_dirty_state()
            return

        self._needs_run_verification = False
        mismatch_reason: str | None = None

        live_run_id = _extract_run_id(status)
        if live_run_id and self.run_id and live_run_id != self.run_id:
            mismatch_reason = f'run_id changed ({self.run_id} -> {live_run_id})'
        elif (
            self.last_hotel_time is not None
            and self.a.clock.now is not None
            and self.a.now < self.last_hotel_time - 30
            and not (self.last_hotel_time >= 1380 and self.a.now <= 120)
        ):
            mismatch_reason = (
                f'hotel_time moved backwards ({format_hotel_time(self.last_hotel_time)} -> '
                f'{format_hotel_time(self.a.now)})'
            )
        elif self.first_event_hash is not None:
            probe = self.a.get('/events?after=0')
            probe_events = rows(probe, 'events')
            if not probe_events and self.seen:
                mismatch_reason = 'event log is empty while saved state had processed events'
            elif probe_events:
                e0 = probe_events[0]
                if str(e0.get('event_id')) == str(self.first_event_id) and _hash_event(e0) != self.first_event_hash:
                    mismatch_reason = 'first event content changed (new simulation/run detected)'

        if mismatch_reason:
            self.logger.warning(
                'Detected new practice/final run (%s); discarding prior persisted state.',
                mismatch_reason,
            )
            saved_manual = set(self.manual_blocked)
            if self.store is not None:
                self.store.archive('new_run', self.logger)
            self._init_empty_state()
            self.manual_blocked = saved_manual
            if live_run_id:
                self.run_id = live_run_id
        elif live_run_id and self.run_id is None:
            self.run_id = live_run_id

    def tick(self) -> bool:
        """Execute one full poll-reconcile-decide-act cycle. Returns False when the day finishes."""
        self._tick_count += 1
        # Only block before events on startup / run verification; otherwise check /status at end of tick
        # so arriving guests and safety messages are never delayed behind /status.
        if self._tick_count == 1 or self._needs_run_verification:
            status = self.a.get('/status')
            self._log_schema_once('/status', status)
            parsed_end = parse_minutes(status.get('ends_at'))
            if parsed_end is not None:
                self._ends_at = parsed_end
            if (
                status.get('finished') is True
                or status.get('day_finished') is True
                or str(status.get('status') or '').lower() in ('finished', 'completed')
            ):
                self.completed = True
                self.save_state()
                if self.store is not None:
                    self.store.archive('completed', self.logger)
                return False
            self._verify_restored_run(status)

        new_events = self._poll_events()
        if self._tick_count == 1:
            self.refresh_bookings(force=True)

        need_rooms = (
            not self.last_rooms
            or new_events > 0
            or bool(
                self.wait
                or self.pending_relocations
                or self.dirty
                or self.clean_busy
                or self.uncertain_actions
                or self.temp_room_blocks_until
                or self.repair_busy
            )
            or not self.command_queue.empty()
            or (self._tick_count % 3 == 1)
        )
        if need_rooms:
            rooms_data = self.a.get('/rooms')
            rooms = rows(rooms_data, 'rooms')
            self._log_schema_once('/rooms', rooms_data, rooms)
            self.last_rooms = rooms
        else:
            rooms = self.last_rooms

        self._load_manual_blocked()
        if need_rooms or new_events > 0:
            self._reconcile_rooms(rooms)
        self._reconcile_uncertain_actions(rooms)
        self._process_commands(rooms)
        self._check_notice_deadlines()

        if not self.paused:
            self._process_messages(rooms, safety_only=True)
            self._process_arrivals(rooms)
            self._process_relocations(rooms)
            self._process_messages(rooms, safety_only=False)
            self._process_repairs()
            self._process_cleaning(rooms)

        if self._tick_count > 1 and new_events == 0 and not self.wait and not self.pending_relocations:
            self.refresh_bookings_step()

        self.print_status_summary(rooms)
        if self._dirty_state:
            self.save_state()

        if self._tick_count > 1:
            status = self.a.get('/status')
            parsed_end = parse_minutes(status.get('ends_at'))
            if parsed_end is not None:
                self._ends_at = parsed_end
            if (
                status.get('finished') is True
                or status.get('day_finished') is True
                or str(status.get('status') or '').lower() in ('finished', 'completed')
            ):
                self.completed = True
                self.save_state()
                if self.store is not None:
                    self.store.archive('completed', self.logger)
                return False
        return True


def _start_console_thread(hotel: Hotel, stop_event: threading.Event) -> threading.Thread | None:
    if not sys.stdin or not sys.stdin.isatty():
        return None

    def reader() -> None:
        while not stop_event.is_set():
            try:
                line = sys.stdin.readline()
            except Exception:
                break
            if not line:
                break
            if line.strip():
                hotel.command_queue.put(line.strip())

    t = threading.Thread(target=reader, name='operator-console', daemon=True)
    t.start()
    return t


def _is_windows_console(stream: Any) -> bool:
    """Return True if stream is attached to a real Win32 console buffer (not a pipe/mintty PTY)."""
    if os.name != 'nt' or stream is None:
        return False
    try:
        import ctypes
        import msvcrt

        handle = msvcrt.get_osfhandle(stream.fileno())
        mode = ctypes.c_uint32()
        return bool(ctypes.windll.kernel32.GetConsoleMode(handle, ctypes.byref(mode)))
    except Exception:
        return False


def _read_masked_windows_key(
    prompt: str,
    getwch: Any = None,
    out: Any = None,
) -> str:
    """Read a key from a Win32 console echoing '*' per character, supporting Backspace and paste."""
    if getwch is None:
        import msvcrt

        getwch = msvcrt.getwch
    out = out or sys.stdout
    out.write(prompt)
    out.flush()
    chars: list[str] = []
    while True:
        ch = getwch()
        if ch in ('\r', '\n'):
            out.write('\n')
            out.flush()
            return ''.join(chars)
        if ch == '\x03':
            out.write('\n')
            out.flush()
            raise KeyboardInterrupt
        if ch in ('\x04', '\x1a'):
            out.write('\n')
            out.flush()
            if not chars:
                raise EOFError('EOF when reading API key')
            return ''.join(chars)
        if ch in ('\x08', '\x7f'):
            if chars:
                chars.pop()
                out.write('\b \b')
                out.flush()
            continue
        if ch in ('\x00', '\xe0'):
            # Discard two-byte extended key code (e.g., arrow/function keys)
            getwch()
            continue
        chars.append(ch)
        out.write('*')
        out.flush()


def prompt_api_key(
    stdin: Any = None,
    stdout: Any = None,
    getwch: Any = None,
    win_console: bool | None = None,
) -> str:
    """Obtain HOTEL_API_KEY securely from env/.env, masked Windows console input, getpass, or stdin fallback."""
    env_key = (os.getenv('HOTEL_API_KEY') or '').strip()
    if env_key:
        return env_key

    in_stream = sys.stdin if stdin is None else stdin
    out_stream = sys.stdout if stdout is None else stdout
    is_tty = bool(in_stream and hasattr(in_stream, 'isatty') and in_stream.isatty())
    use_win_masked = _is_windows_console(in_stream) if win_console is None else win_console

    if is_tty and (use_win_masked or getwch is not None):
        out_stream.write('HOTEL_API_KEY not set. Input below is masked with * (paste or type, then press Enter).\n')
        out_stream.flush()
        return _read_masked_windows_key('Hotel API key: ', getwch=getwch, out=out_stream).strip()

    if is_tty:
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter('always', getpass.GetPassWarning)
            try:
                val = getpass.getpass('Hotel API key (input hidden, press Enter): ')
                if not any(issubclass(w.category, getpass.GetPassWarning) for w in caught):
                    return val.strip()
            except Exception:
                pass

    out_stream.write(
        'Hidden console echo is unavailable in this terminal. '
        'Reading from stdin (tip: set $env:HOTEL_API_KEY or .env so nothing echoes).\n'
        'Hotel API key: '
    )
    out_stream.flush()
    line = in_stream.readline() if in_stream else ''
    return line.strip()


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description='Autonomous Hotel Management Agent')
    parser.add_argument('--base-url', default=BASE_URL, help='Override Hotel API base URL')
    parser.add_argument('--ca-file', default=None, help='Optional path to a custom CA bundle (.pem) for TLS verification')
    parser.add_argument('--state-file', default=DEFAULT_STATE_FILE, help='Path to persistent state file')
    parser.add_argument('--fresh', action='store_true', help='Ignore previous persisted state on startup')
    parser.add_argument('--no-interactive', action='store_true', help='Disable stdin operator console')
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    load_dotenv()
    args = parse_args(argv)

    clock = HotelClock()
    logger = configure_logging(clock)

    try:
        key = prompt_api_key()
    except (KeyboardInterrupt, EOFError):
        logger.info('Cancelled during API key prompt.')
        return 0
    if not key:
        logger.error('Empty HOTEL_API_KEY; exiting.')
        return 1

    ssl_context = build_ssl_context(ca_file=args.ca_file)
    api = API(key, base_url=args.base_url, clock=clock, logger=logger, ssl_context=ssl_context)
    hotel = Hotel(api, state_file=args.state_file, logger=logger, fresh=args.fresh)

    stop_event = threading.Event()
    if not args.no_interactive:
        _start_console_thread(hotel, stop_event)
        if sys.stdin and sys.stdin.isatty():
            logger.info('Interactive console active. Type "help" for manual commands.')

    try:
        while True:
            try:
                if not hotel.tick():
                    break
            except APITransientError as exc:
                logger.warning('Transient server outage (%s); recovering and continuing in 0.8s', exc)
                hotel.save_state()
                time.sleep(0.8)
                continue
            time.sleep(0.02)
        logger.info('Hotel day finished cleanly (total API requests=%d).', api.total_requests)
        return 0
    except APIDayFinishedError as exc:
        logger.info('Hotel day finished (%s; total API requests=%d).', exc, api.total_requests)
        hotel.completed = True
        hotel.save_state()
        if hotel.store is not None:
            hotel.store.archive('completed', logger)
        return 0
    except KeyboardInterrupt:
        hotel.save_state()
        logger.info('Stopped by operator; state saved safely.')
        return 0
    except APIAuthError as exc:
        logger.error('Authentication error: %s', exc)
        return 2
    except APITLSError as exc:
        logger.error(
            'TLS certificate verification failed (%s). '
            'Check your system date/time (currently %s) or contact the server administrator if the server certificate is expired.',
            exc,
            datetime.now().strftime('%Y-%m-%d %H:%M:%S'),
        )
        return 4
    except UncertainActionError as exc:
        logger.critical('Agent halted for safety: %s', exc)
        return 3
    except Exception:
        hotel.save_state()
        logger.exception('Unexpected fatal error; state saved. Inspect hotel.log and API state before restarting.')
        return 1
    finally:
        stop_event.set()


if __name__ == '__main__':
    raise SystemExit(main())
