"""Comprehensive unit, mocked API, and full-day simulation tests for hotel.py."""

from __future__ import annotations

import io
import json
import logging
import os
import ssl
import tempfile
import unittest
from typing import Any
from urllib.error import HTTPError, URLError
from urllib.parse import parse_qs, urlparse

import hotel
from hotel import (
    ALLOWED_REPLY_TOPICS_SET,
    API,
    APIAuthError,
    APIDayFinishedError,
    APITLSError,
    APITransientError,
    Hotel,
    HotelClock,
    UncertainActionError,
    analyze_booking,
    build_ssl_context,
    classify,
    classify_detailed,
    compose_reply,
    elapsed_minutes,
    format_hotel_time,
    minutes,
    parse_minutes,
    prompt_api_key,
    reply,
    should_escalate,
    suitable,
)


def make_20_rooms() -> list[dict[str, Any]]:
    rooms: list[dict[str, Any]] = []
    for floor in range(1, 5):
        for unit in range(1, 6):
            num = floor * 100 + unit
            rtype = 'single' if unit in (1, 2) else ('double' if unit in (3, 4) else 'family')
            rooms.append(
                {
                    'room': num,
                    'floor': floor,
                    'type': rtype,
                    'occupied_by': None,
                    'clean': True,
                    'cleaner_inside': False,
                }
            )
    return rooms


class FakeHTTPResponse:
    def __init__(self, payload: Any, status: int = 200, raw_bytes: bytes | None = None) -> None:
        self.status = status
        self._raw = raw_bytes if raw_bytes is not None else json.dumps(payload).encode('utf-8')

    def read(self) -> bytes:
        return self._raw

    def __enter__(self) -> FakeHTTPResponse:
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> bool:
        return False


def make_http_error(code: int, body: str = '', headers: dict[str, str] | None = None) -> HTTPError:
    return HTTPError(
        url='https://example.test/api',
        code=code,
        msg=f'HTTP {code}',
        hdrs=headers or {},
        fp=io.BytesIO(body.encode('utf-8')),
    )


class MockHotelServer:
    """In-memory simulation of the Hotel v1 API including 1h-stale bookings and timed cleaners/repairs."""

    def __init__(self) -> None:
        self.now = 360  # 06:00
        self.finished = False
        self.rooms = make_20_rooms()
        self.bookings_live: dict[str, dict[str, Any]] = {}
        self.bookings_history: list[tuple[int, dict[str, dict[str, Any]]]] = []
        self.events: list[dict[str, Any]] = []
        self.next_event_id = 1
        self.page_size = 2

        self.active_cleans: dict[int, int] = {}  # room -> finish_at
        self.active_repair: tuple[int, int] | None = None  # (room, finish_at)

        self.replies: list[dict[str, Any]] = []
        self.assigns: list[dict[str, Any]] = []
        self.cleans: list[dict[str, Any]] = []
        self.repair_calls: list[dict[str, Any]] = []
        self.sla_failures: list[str] = []
        self.wait_start: dict[str, int] = {}
        self.dirty_start: dict[int, int] = {}
        self.msg_start: dict[str, tuple[int, bool]] = {}
        self.repair_start: dict[int, int] = {}

    def _snapshot_bookings(self) -> None:
        snap = {k: dict(v) for k, v in self.bookings_live.items()}
        self.bookings_history.append((self.now, snap))

    def add_event(self, etype: str, data: dict[str, Any]) -> None:
        eid = self.next_event_id
        self.next_event_id += 1
        self.events.append(
            {
                'event_id': eid,
                'type': etype,
                'occurred_at': format_hotel_time(self.now),
                'data': data,
            }
        )

    def add_booking(self, booking: dict[str, Any], emit_event: bool = True) -> None:
        bid = str(booking['booking_id'])
        self.bookings_live[bid] = dict(booking)
        if emit_event:
            self.add_event('booking.created', {'booking_id': bid, 'booking': dict(booking)})

    def change_booking(self, bid: str, changes: dict[str, Any]) -> None:
        self.bookings_live[bid].update(changes)
        self.add_event('booking.changed', {'booking_id': bid, 'changes': dict(changes)})

    def cancel_booking(self, bid: str) -> None:
        self.bookings_live[bid]['status'] = 'cancelled'
        self.add_event('booking.cancelled', {'booking_id': bid})

    def arrive(self, bid: str) -> None:
        self.wait_start[bid] = self.now
        self.add_event('guest.arrived', {'booking_id': bid})

    def checkout(self, bid: str) -> None:
        room_obj = next(r for r in self.rooms if r['occupied_by'] == bid)
        room_obj['occupied_by'] = None
        room_obj['clean'] = False
        self.bookings_live[bid]['status'] = 'checked_out'
        self.dirty_start[room_obj['room']] = self.now
        self.add_event('guest.checked_out', {'booking_id': bid, 'room': room_obj['room']})

    def send_message(self, mid: str, bid: str, text: str, is_safety: bool = False) -> None:
        self.msg_start[mid] = (self.now, is_safety)
        self.add_event('message.received', {'message_id': mid, 'booking_id': bid, 'text': text})

    def send_notice(self, text: str, deadline: str | None = None) -> None:
        payload: dict[str, Any] = {'text': text}
        if deadline:
            payload['deadline'] = deadline
        self.add_event('notice', payload)

    def advance(self, mins: int) -> None:
        for _ in range(mins):
            self.now += 1
            if self.now % 10 == 0:
                self._snapshot_bookings()

            # Complete cleanings
            done_clean = [rm for rm, fin in self.active_cleans.items() if self.now >= fin]
            for rm in done_clean:
                self.active_cleans.pop(rm)
                room_obj = next(r for r in self.rooms if r['room'] == rm)
                room_obj['clean'] = True
                room_obj['cleaner_inside'] = False
                self.dirty_start.pop(rm, None)
                self.add_event('cleaning.finished', {'room': rm})

            # Complete repair
            if self.active_repair and self.now >= self.active_repair[1]:
                rm = self.active_repair[0]
                self.active_repair = None
                self.add_event('repair.finished', {'room': rm})

            # Check SLAs
            for bid, st in list(self.wait_start.items()):
                if self.now - st > 30:
                    self.sla_failures.append(f'arrival SLA exceeded for {bid} at {format_hotel_time(self.now)}')
            for rm, st in list(self.dirty_start.items()):
                if self.now - st > 240:
                    self.sla_failures.append(f'clean SLA exceeded for {rm} at {format_hotel_time(self.now)}')
            for mid, (st, is_safety) in list(self.msg_start.items()):
                limit = 30 if is_safety else 120
                if self.now - st > limit:
                    self.sla_failures.append(f'message SLA exceeded for {mid} at {format_hotel_time(self.now)}')
            for rm, st in list(self.repair_start.items()):
                if self.now - st > 120:
                    self.sla_failures.append(f'repair SLA exceeded for {rm} at {format_hotel_time(self.now)}')

    def opener(self, req: Any, timeout: float = 8.0) -> FakeHTTPResponse:
        parsed = urlparse(req.full_url)
        path = parsed.path.replace('/api/hotel/v1', '')
        qs = parse_qs(parsed.query)
        method = req.get_method()
        htime = format_hotel_time(self.now)

        if method == 'GET':
            if path == '/status':
                return FakeHTTPResponse({'hotel_time': htime, 'finished': self.finished})
            if path == '/events':
                after = int(qs.get('after', ['0'])[0])
                matching = [e for e in self.events if int(e['event_id']) > after]
                page = matching[: self.page_size]
                more = len(matching) > self.page_size
                nxt = page[-1]['event_id'] if more and page else None
                return FakeHTTPResponse({'hotel_time': htime, 'events': page, 'next': nxt})
            if path == '/bookings':
                # Return snapshot from ~60 minutes ago to simulate stale report!
                target = self.now - 60
                chosen: dict[str, dict[str, Any]] = {}
                for snap_time, snap in self.bookings_history:
                    if snap_time <= target:
                        chosen = snap
                return FakeHTTPResponse({'hotel_time': htime, 'bookings': list(chosen.values())})
            if path == '/rooms':
                return FakeHTTPResponse({'hotel_time': htime, 'rooms': [dict(r) for r in self.rooms]})

        elif method == 'POST':
            body = json.loads(req.data.decode('utf-8'))
            if path == '/assign':
                assert set(body.keys()) == {'booking_id', 'room'}, f'Unexpected /assign payload: {body}'
                bid = str(body['booking_id'])
                rm = int(body['room'])
                room_obj = next(r for r in self.rooms if r['room'] == rm)
                if room_obj['occupied_by'] or not room_obj['clean'] or room_obj['cleaner_inside']:
                    raise make_http_error(409, 'Room not available')
                # Clear prior room if relocating
                for r in self.rooms:
                    if r['occupied_by'] == bid:
                        r['occupied_by'] = None
                room_obj['occupied_by'] = bid
                self.wait_start.pop(bid, None)
                self.assigns.append(body)
                return FakeHTTPResponse({'hotel_time': htime, 'success': True})

            if path == '/reply':
                assert set(body.keys()) == {'message_id', 'text', 'topics', 'escalate'}, f'Unexpected /reply payload: {body}'
                assert isinstance(body['topics'], list) and len(body['topics']) >= 1
                assert set(body['topics']).issubset(ALLOWED_REPLY_TOPICS_SET), f'Disallowed topics: {body["topics"]}'
                assert isinstance(body['escalate'], bool)
                mid = str(body['message_id'])
                self.msg_start.pop(mid, None)
                self.replies.append(body)
                return FakeHTTPResponse({'hotel_time': htime, 'success': True})

            if path == '/clean':
                assert set(body.keys()) == {'room'}, f'Unexpected /clean payload: {body}'
                rm = int(body['room'])
                room_obj = next(r for r in self.rooms if r['room'] == rm)
                if room_obj['occupied_by']:
                    raise make_http_error(409, 'Cannot clean occupied room')
                if len(self.active_cleans) >= 2:
                    raise make_http_error(409, 'No free cleaners')
                room_obj['cleaner_inside'] = True
                self.active_cleans[rm] = self.now + 30
                self.cleans.append(body)
                return FakeHTTPResponse({'hotel_time': htime, 'success': True})

            if path == '/repair':
                assert set(body.keys()) == {'room'}, f'Unexpected /repair payload: {body}'
                rm = int(body['room'])
                if self.active_repair is not None:
                    raise make_http_error(409, 'Repair person busy')
                self.active_repair = (rm, self.now + 45)
                self.repair_start.pop(rm, None)
                self.repair_calls.append(body)
                return FakeHTTPResponse({'hotel_time': htime, 'success': True})

        raise make_http_error(404, f'Unknown endpoint {method} {path}')


class CoreLogicTests(unittest.TestCase):
    def test_time_parsing_and_midnight_wrap(self) -> None:
        self.assertEqual(minutes('06:30'), 390)
        self.assertEqual(parse_minutes('00:00'), 0)
        self.assertEqual(parse_minutes('1:45pm'), 13 * 60 + 45)
        self.assertEqual(parse_minutes('12:00pm'), 12 * 60)
        self.assertEqual(parse_minutes('12:30am'), 30)
        self.assertEqual(parse_minutes('2026-12-10T23:45:00Z'), 23 * 60 + 45)
        self.assertIsNone(parse_minutes(''))
        self.assertEqual(elapsed_minutes(1430, 10), 20)

    def test_rooms_suitability_and_comments(self) -> None:
        r101 = dict(room=101, floor=1, type='single', occupied_by=None, clean=True, cleaner_inside=False)
        r201 = dict(room=201, floor=2, type='single', occupied_by=None, clean=True, cleaner_inside=False)
        r405 = dict(room=405, floor=4, type='family', occupied_by=None, clean=True, cleaner_inside=False)

        self.assertTrue(suitable(dict(room_type='single', step_free=True), r101))
        self.assertFalse(suitable(dict(room_type='single', step_free=True), r201))
        self.assertFalse(suitable(dict(room_type='double'), r101))
        self.assertFalse(suitable(dict(), r101))  # missing room_type must not risk downgrade
        self.assertFalse(suitable(dict(room_type='single'), dict(r101, clean=False)))
        self.assertFalse(suitable(dict(room_type='single'), dict(r101, occupied_by='x')))
        self.assertFalse(suitable(dict(room_type='single'), dict(r101, cleaner_inside=True)))

        # Comment NLP
        self.assertTrue(suitable(dict(room_type='single', comment='Guest uses a wheelchair'), r101))
        self.assertFalse(suitable(dict(room_type='single', comment='Guest uses a wheelchair'), r201))
        self.assertFalse(suitable(dict(room_type='single', comment='Not ground floor please'), r101))
        self.assertTrue(suitable(dict(room_type='single', comment='Not ground floor please'), r201))
        self.assertTrue(suitable(dict(room_type='single', comment='Top floor and crib for baby'), r405))
        self.assertFalse(suitable(dict(room_type='single', comment='Top floor and crib for baby'), r201))
        self.assertTrue(analyze_booking(dict(room_type='single', comment='Quiet high floor')).prefer_quiet)

    def test_messages_classification_and_policy(self) -> None:
        self.assertIn('refund', classify('I want my money back'))
        self.assertIn('safety', classify('There is smoke in the hallway'))
        self.assertIn('room_problem', classify('The shower is broken'))

        # Unsupported internal topics map cleanly to allowed API topics while preserving rich reply text
        self.assertIn('housekeeping', classify_detailed('Room is dirty and missing towels'))
        self.assertEqual(classify('Room is dirty and missing towels'), ['question'])
        self.assertIn('housekeeping', reply(classify_detailed('Room is dirty and missing towels')).lower())
        self.assertIn('late_checkout', classify_detailed('Can we have a late check-out?'))
        self.assertEqual(classify('Can we have a late check-out?'), ['question'])
        self.assertTrue(set(classify('Broken AC, loud party, need towels, and late checkout?')).issubset(ALLOWED_REPLY_TOPICS_SET))

        # Negation handling
        self.assertNotIn('refund', classify('No refund needed, just asking about breakfast?'))
        self.assertNotIn('room_problem', classify('Nothing is broken, just checking wifi password'))

        # Multi-topic
        multi = classify('The heater is broken, there is loud noise, and I want compensation!')
        self.assertTrue({'room_problem', 'noise', 'refund'}.issubset(set(multi)))

        # Policy: refund never promised; generic question boilerplate omitted when specific topics answer
        self.assertNotIn('assist with your request', reply(['lost_property', 'amenities', 'question']).lower())
        self.assertIn('assist with your request', reply(['question']).lower())
        refund_reply = reply(['refund']).lower()
        self.assertIn('manager', refund_reply)
        self.assertNotIn('we will refund', refund_reply)
        self.assertNotIn('approved', refund_reply)
        self.assertTrue(should_escalate(['refund']))
        self.assertTrue(should_escalate(['safety', 'room_problem']))
        self.assertFalse(should_escalate(['room_problem', 'noise', 'question']))


class VirtualClockPatch:
    """Context manager advancing a virtual monotonic clock on sleep so simulated tests run instantly."""

    def __init__(self) -> None:
        self.now = 100.0
        self._orig_sleep = hotel.time.sleep
        self._orig_mono = hotel.time.monotonic

    def __enter__(self) -> VirtualClockPatch:
        def fake_sleep(sec: float) -> None:
            self.now += max(0.0, float(sec))

        def fake_mono() -> float:
            self.now += 0.0001
            return self.now

        hotel.time.sleep = fake_sleep
        hotel.time.monotonic = fake_mono
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> bool:
        hotel.time.sleep = self._orig_sleep
        hotel.time.monotonic = self._orig_mono
        return False


class AllocationAndQueueTests(unittest.TestCase):
    def setUp(self) -> None:
        self._vclock = VirtualClockPatch()
        self._vclock.__enter__()

    def tearDown(self) -> None:
        self._vclock.__exit__(None, None, None)

    def _make_hotel(self, server: MockHotelServer, tmpdir: str, fresh: bool = True) -> Hotel:
        clock = HotelClock()
        logger = logging.getLogger('test_hotel')
        logger.handlers.clear()
        logger.addHandler(logging.NullHandler())
        api = API('test-key', clock=clock, logger=logger, opener=server.opener)
        return Hotel(
            api,
            state_file=os.path.join(tmpdir, 'state.json'),
            blocked_file=os.path.join(tmpdir, 'blocked.json'),
            notice_file=os.path.join(tmpdir, 'notice.txt'),
            commands_file=os.path.join(tmpdir, 'cmds.json'),
            logger=logger,
            fresh=fresh,
        )

    def test_preserves_floor1_and_avoids_unnecessary_upgrades(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            srv = MockHotelServer()
            # Make only floor-1 singles (101, 102) and floor-2 double (203) clean; 201/301/401 dirty
            for r in srv.rooms:
                if r['room'] in (201, 202, 301, 302, 401, 402):
                    r['clean'] = False
            # Regular single guest arrives first, AND an expected step-free single guest is booked
            srv.add_booking({'booking_id': 'b_reg', 'room_type': 'single', 'step_free': False})
            srv.add_booking({'booking_id': 'b_sf1', 'room_type': 'single', 'step_free': True})
            srv.add_booking({'booking_id': 'b_sf2', 'room_type': 'single', 'step_free': True})
            srv.arrive('b_reg')

            h = self._make_hotel(srv, tmp)
            h.tick()
            # b_reg should be upgraded to 203 instead of consuming the last 2 floor-1 singles needed by b_sf1 & b_sf2!
            self.assertEqual(h.assigned['b_reg'], '203')

            # Now remove b_sf1/b_sf2 scenario: if NO step-free demand exists, regular single takes 101 instead of upgrading to double
            srv2 = MockHotelServer()
            for r in srv2.rooms:
                if r['room'] in (201, 202, 301, 302, 401, 402):
                    r['clean'] = False
            srv2.add_booking({'booking_id': 'b_only', 'room_type': 'single', 'step_free': False})
            srv2.arrive('b_only')
            h2 = self._make_hotel(srv2, tmp)
            h2.tick()
            self.assertEqual(h2.assigned['b_only'], '101')

    def test_guest_leaves_after_30m_wait_and_stale_bookings_do_not_revert_events(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            # 1) Guest waiting >= 30m leaves and must NOT be assigned later when rooms become clean
            srv = MockHotelServer()
            for r in srv.rooms:
                r['clean'] = False
            srv.add_booking({'booking_id': 'b_left', 'room_type': 'single', 'step_free': False})
            srv.arrive('b_left')

            h = self._make_hotel(srv, tmp)
            h.tick()  # t=06:00, cleaners start
            srv.advance(35)  # t=06:35 (>30m wait; rooms clean now, but guest already left!)
            h.tick()
            self.assertNotIn('b_left', h.assigned)
            self.assertEqual(len(srv.assigns), 0)
            self.assertIn('b_left', h.expired_wait)

            # 2) Stale /bookings (1h behind) must NOT revert newer booking.changed upgrade
            srv2 = MockHotelServer()
            srv2.add_booking({'booking_id': 42, 'room_type': 'single', 'step_free': False})
            srv2._snapshot_bookings()
            srv2.advance(65)  # snapshot now available as 'single'
            srv2.change_booking('42', {'room_type': 'family'})
            srv2.arrive('42')

            h2 = self._make_hotel(srv2, tmp)
            h2.tick()
            self.assertIn('42', h2.assigned)
            self.assertEqual(int(h2.assigned['42']) % 10, 5)
            # Integer booking_id preserved in POST /assign payload
            self.assertEqual(srv2.assigns[0]['booking_id'], 42)

    def test_practice_state_does_not_contaminate_new_run(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            # Scenario A: Completed practice day archives state so next run starts clean
            srv1 = MockHotelServer()
            srv1.add_booking({'booking_id': 'p1', 'room_type': 'single'})
            srv1.arrive('p1')
            h1 = self._make_hotel(srv1, tmp, fresh=True)
            h1.tick()
            srv1.finished = True
            self.assertFalse(h1.tick())
            self.assertFalse(os.path.exists(os.path.join(tmp, 'state.json')))

            # Scenario B: Aborted practice day (not finished) followed by a brand new run on same key
            srv2 = MockHotelServer()
            srv2.now = 840  # 14:00
            srv2.add_booking({'booking_id': 'old_b', 'room_type': 'single'})
            srv2.arrive('old_b')
            h2 = self._make_hotel(srv2, tmp, fresh=True)
            h2.tick()
            h2.save_state()
            self.assertTrue(os.path.exists(os.path.join(tmp, 'state.json')))

            # New run starts at 06:00 with new events (same key!)
            srv3 = MockHotelServer()
            srv3.add_booking({'booking_id': 'new_b', 'room_type': 'double'})
            srv3.arrive('new_b')
            srv3.send_message('new_m', 'new_b', 'No hot water in shower')
            h3 = self._make_hotel(srv3, tmp, fresh=False)
            h3.tick()
            self.assertIn('new_b', h3.assigned)
            self.assertNotIn('old_b', h3.assigned)
            self.assertEqual(len(srv3.replies), 1)
            self.assertEqual(srv3.replies[0]['topics'], ['room_problem'])

    def test_pagination_restart_recovery_and_no_duplicates(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            srv = MockHotelServer()
            srv.page_size = 2
            srv.add_booking({'booking_id': 'b1', 'room_type': 'single'})
            srv.arrive('b1')
            srv.send_message('m1', 'b1', 'There is a leak in the bathroom', is_safety=False)
            srv.send_message('m2', 'b1', 'Smoke alarm is ringing!', is_safety=True)

            h1 = self._make_hotel(srv, tmp, fresh=True)
            h1.tick()

            self.assertEqual(len(srv.replies), 2)
            # Safety message must be replied to first!
            self.assertEqual(srv.replies[0]['message_id'], 'm2')
            self.assertTrue(srv.replies[0]['escalate'])
            self.assertFalse(srv.replies[1]['escalate'])
            self.assertEqual(len(srv.repair_calls), 1)
            self.assertEqual(len(srv.assigns), 1)

            # Restart agent from saved state
            h2 = self._make_hotel(srv, tmp, fresh=False)
            h2.tick()
            # Zero duplicate actions after restart
            self.assertEqual(len(srv.replies), 2)
            self.assertEqual(len(srv.repair_calls), 1)
            self.assertEqual(len(srv.assigns), 1)

    def test_notice_evacuation_relocation_and_unknown_notice(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            srv = MockHotelServer()
            srv.add_booking({'booking_id': 'b1', 'room_type': 'single', 'step_free': True})
            srv.arrive('b1')
            h = self._make_hotel(srv, tmp)
            h.tick()
            self.assertEqual(h.assigned['b1'], '101')

            # Flooding notice in room 101 -> should block 101, queue repair, and relocate b1 to 102!
            srv.send_notice('Flooding in room 101, evacuate guest immediately', deadline='07:00')
            srv.send_notice('VIP inspector arriving at front desk', deadline='08:00')
            h.tick()

            self.assertIn('101', h.blocked)
            self.assertEqual(h.assigned['b1'], '102')
            self.assertTrue(os.path.exists(os.path.join(tmp, 'notice.txt')))
            unknown = [n for n in h.notices.values() if n.status == 'manual_required']
            self.assertEqual(len(unknown), 1)

            # Manual command acknowledges unknown notice and blocks/unblocks room
            h.command_queue.put(f'ack {unknown[0].notice_id}')
            h.command_queue.put('block 303')
            h.tick()
            self.assertEqual(h.notices[unknown[0].notice_id].status, 'resolved')
            self.assertIn('303', h.blocked)

    def test_operator_file_commands_pause_and_concurrency_limits(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            srv = MockHotelServer()
            # 3 dirty rooms (one occupied, two vacant) + 2 repair requests
            for r in srv.rooms:
                if r['room'] in (201, 202, 203):
                    r['clean'] = False
                if r['room'] == 201:
                    r['occupied_by'] = 'occ_guest'
            srv.add_booking({'booking_id': 'b_wait', 'room_type': 'single'})
            srv.arrive('b_wait')

            cmd_path = os.path.join(tmp, 'cmds.json')
            with open(cmd_path, 'w', encoding='utf-8') as f:
                json.dump(['pause'], f)

            h = self._make_hotel(srv, tmp)
            h.tick()
            # While paused, no automated assign or clean occurs
            self.assertEqual(len(srv.assigns), 0)
            self.assertEqual(len(srv.cleans), 0)

            with open(cmd_path, 'w', encoding='utf-8') as f:
                json.dump(['resume', 'repair 301', 'repair 302'], f)
            h.tick()
            # Resumed: guest assigned, at most 1 repair dispatched, and occupied dirty 201 never cleaned
            self.assertEqual(len(srv.assigns), 1)
            self.assertEqual(len(srv.repair_calls), 1)
            cleaned_rooms = {c['room'] for c in srv.cleans}
            self.assertNotIn(201, cleaned_rooms)
            self.assertLessEqual(len(srv.cleans), 2)


class APIRateLimitAndFailureTests(unittest.TestCase):
    def test_rate_limiter_never_exceeds_5_rps(self) -> None:
        calls = 0

        def fake_open(req: Any, timeout: float = 8.0) -> FakeHTTPResponse:
            nonlocal calls
            calls += 1
            return FakeHTTPResponse({'hotel_time': '08:00', 'ok': True})

        api = API('k', opener=fake_open)
        start = hotel.time.monotonic()
        for _ in range(7):
            api.get('/status')
        elapsed = hotel.time.monotonic() - start
        self.assertEqual(calls, 7)
        # 7 requests at <= 5/sec must take at least 1.0s
        self.assertGreaterEqual(elapsed, 1.0)

    def test_get_retries_transient_and_auth_fails_fast(self) -> None:
        attempts = 0

        def flaky_get(req: Any, timeout: float = 8.0) -> FakeHTTPResponse:
            nonlocal attempts
            attempts += 1
            if attempts == 1:
                raise make_http_error(503, 'temp down')
            if attempts == 2:
                return FakeHTTPResponse(None, raw_bytes=b'{bad json')
            return FakeHTTPResponse({'hotel_time': '09:00', 'status': 'ok'})

        api = API('k', opener=flaky_get)
        with VirtualClockPatch():
            res = api.get('/status')
        self.assertEqual(attempts, 3)
        self.assertEqual(res['status'], 'ok')

        def auth_fail(req: Any, timeout: float = 8.0) -> FakeHTTPResponse:
            raise make_http_error(401, 'bad token')

        api2 = API('k', opener=auth_fail)
        with self.assertRaises(APIAuthError):
            api2.get('/status')

    def test_tls_verification_error_fails_fast(self) -> None:
        attempts = 0

        def bad_tls(req: Any, timeout: float = 8.0) -> FakeHTTPResponse:
            nonlocal attempts
            attempts += 1
            raise URLError(ssl.SSLCertVerificationError(1, 'certificate has expired'))

        api = API('k', opener=bad_tls)
        with self.assertRaises(APITLSError):
            api.get('/status')
        self.assertEqual(attempts, 1)

    def test_build_ssl_context_enforces_strict_verification(self) -> None:
        ctx = build_ssl_context()
        self.assertEqual(ctx.verify_mode, ssl.CERT_REQUIRED)
        self.assertTrue(ctx.check_hostname)
        now = hotel.time.time()
        for ca in ctx.get_ca_certs():
            if ca.get('notAfter'):
                self.assertGreater(ssl.cert_time_to_seconds(ca['notAfter']), now)

    def test_prompt_api_key_windows_masked_and_fallback(self) -> None:
        orig_env = os.environ.pop('HOTEL_API_KEY', None)
        try:
            # 1) Windows console masked input with '*' + Backspace + ignored arrow key
            keys = iter(['a', 'b', 'x', '\x08', '\xe0', 'H', 'c', '\r'])

            class FakeTTY(io.StringIO):
                def isatty(self) -> bool:
                    return True

            out = io.StringIO()
            got = prompt_api_key(stdin=FakeTTY(), stdout=out, getwch=lambda: next(keys), win_console=True)
            self.assertEqual(got, 'abc')
            self.assertIn('***\b \b*', out.getvalue())
            self.assertNotIn('abc', out.getvalue())

            # 2) Non-TTY / Windows pseudo-TTY fallback reads stdin without hanging
            out2 = io.StringIO()
            got2 = prompt_api_key(stdin=io.StringIO('hotel_fallback_123\n'), stdout=out2, win_console=False)
            self.assertEqual(got2, 'hotel_fallback_123')

            # 3) Env var takes precedence over interactive prompt
            os.environ['HOTEL_API_KEY'] = '  hotel_env_key  '
            self.assertEqual(prompt_api_key(stdin=io.StringIO('ignored\n'), stdout=io.StringIO()), 'hotel_env_key')
        finally:
            if orig_env is not None:
                os.environ['HOTEL_API_KEY'] = orig_env
            else:
                os.environ.pop('HOTEL_API_KEY', None)

    def test_http_503_continuous_recovery_and_410_day_over(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, VirtualClockPatch():
            srv = MockHotelServer()
            for r in srv.rooms:
                if r['room'] == 405:
                    r['clean'] = False
            srv.add_booking({'booking_id': 'B7030', 'room_type': 'double', 'children': 1, 'step_free': False, 'comment': 'We are coming by train.'})
            srv.arrive('B7030')

            fail_next_clean = True
            fail_next_assign = True

            def flaky_opener(req: Any, timeout: float = 8.0) -> FakeHTTPResponse:
                nonlocal fail_next_clean, fail_next_assign
                if req.get_method() == 'POST':
                    if '/clean' in req.full_url and fail_next_clean:
                        fail_next_clean = False
                        raise make_http_error(503, '{"error":"The hotel system is not responding.","hotel_time":"06:05"}')
                    if '/assign' in req.full_url and fail_next_assign:
                        fail_next_assign = False
                        raise make_http_error(503, '{"error":"The hotel system is not responding.","hotel_time":"06:05"}')
                return srv.opener(req, timeout=timeout)

            logger = logging.getLogger('test_503')
            logger.handlers.clear()
            logger.addHandler(logging.NullHandler())
            api = API('k', logger=logger, opener=flaky_opener)
            h = Hotel(api, state_file=os.path.join(tmp, 'state.json'), logger=logger, fresh=True)

            # Tick 1: hits 503 on POST /assign AND POST /clean (must NOT crash!)
            h.tick()
            self.assertNotIn('B7030', h.assigned)
            # Tick 2: fresh /rooms poll clears both 503 locks -> assigns B7030 and cleans 405 immediately!
            h.tick()
            self.assertIn('B7030', h.assigned)
            self.assertEqual(len(srv.cleans), 1)
            self.assertEqual(srv.cleans[0]['room'], 405)

            # HTTP 410 ends day cleanly via APIDayFinishedError
            def ended_opener(req: Any, timeout: float = 8.0) -> FakeHTTPResponse:
                raise make_http_error(410, '{"error":"The hotel day is over."}')

            api_end = API('k', logger=logger, opener=ended_opener)
            with self.assertRaises(APIDayFinishedError):
                api_end.get('/status')


class PracticeRegressionTests(unittest.TestCase):
    def setUp(self) -> None:
        self._vclock = VirtualClockPatch()
        self._vclock.__enter__()

    def tearDown(self) -> None:
        self._vclock.__exit__(None, None, None)

    def _make_hotel(self, opener: Any, tmp: str) -> Hotel:
        logger = logging.getLogger('reg_test')
        logger.handlers.clear()
        logger.addHandler(logging.NullHandler())
        api = API('reg-key', clock=HotelClock(), logger=logger, opener=opener)
        return Hotel(
            api,
            state_file=os.path.join(tmp, 'state.json'),
            blocked_file=os.path.join(tmp, 'blocked.json'),
            notice_file=os.path.join(tmp, 'notice.txt'),
            commands_file=os.path.join(tmp, 'cmds.json'),
            logger=logger,
            fresh=True,
        )

    def test_paginated_bookings_and_missing_room_type_fallback_prevents_b7011_walkout(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            # Part A: /bookings paginated (8 per page) -> B7011 is on page 2
            srv = MockHotelServer()
            for i in range(1, 9):
                srv.add_booking({'booking_id': f'B690{i}', 'room_type': 'single', 'step_free': False}, emit_event=False)
            srv.add_booking({'booking_id': 'B7011', 'room_type': 'double', 'step_free': False}, emit_event=False)
            srv._snapshot_bookings()
            srv.advance(65)
            srv.arrive('B7011')

            def paged_bookings_opener(req: Any, timeout: float = 8.0) -> FakeHTTPResponse:
                if req.get_method() == 'GET' and '/bookings' in req.full_url:
                    qs = parse_qs(urlparse(req.full_url).query)
                    page = int(qs.get('page', ['1'])[0])
                    all_b = list(srv.bookings_live.values())
                    chunk = all_b[(page - 1) * 8 : page * 8]
                    return FakeHTTPResponse({'hotel_time': format_hotel_time(srv.now), 'bookings': chunk, 'page': page, 'total_pages': 2})
                return srv.opener(req, timeout=timeout)

            h = self._make_hotel(paged_bookings_opener, tmp)
            h.tick()
            self.assertIn('B7011', h.assigned)
            assigned_rm = int(h.assigned['B7011'])
            self.assertIn(assigned_rm % 10, (3, 4))  # got exact double match!

            # Part B: Even if /bookings omits B7011 completely (only booking.changed with arrival_time),
            # fallback assigns a clean family room after 10m so guest does not walk out!
            srv2 = MockHotelServer()
            srv2.add_event('booking.changed', {'booking_id': 'B7011', 'arrival_time': '06:00'})
            srv2.arrive('B7011')
            h2 = self._make_hotel(srv2.opener, tmp)
            h2.tick()
            self.assertNotIn('B7011', h2.assigned)  # waits initially while refreshing /bookings
            srv2.advance(12)
            h2.tick()
            self.assertIn('B7011', h2.assigned)
            self.assertEqual(int(h2.assigned['B7011']) % 10, 5)  # family room = never a downgrade

            # Part C: Unknown room_type MUST NEVER fall back to double even at 25m when family rooms are dirty
            srv3 = MockHotelServer()
            for r in srv3.rooms:
                if r['room'] in (105, 205, 305, 405):
                    r['clean'] = False
            srv3.add_event('booking.changed', {'booking_id': 'B_UNK', 'arrival_time': '06:00'})
            srv3.arrive('B_UNK')
            h3 = self._make_hotel(srv3.opener, tmp)
            h3.tick()
            srv3.advance(25)  # 06:25 (past 22m, before 30m): family rooms still dirty, doubles clean
            h3.tick()
            self.assertNotIn('B_UNK', h3.assigned)  # MUST NOT assign double!
            # Once a family room finishes cleaning, B_UNK gets assigned to family!
            srv3.active_cleans.pop(105, None)
            srv3.rooms[4]['clean'] = True
            srv3.rooms[4]['cleaner_inside'] = False
            h3.wait['B_UNK'] = srv3.now - 15  # still within 30m wait window
            h3.tick()
            self.assertIn('B_UNK', h3.assigned)
            self.assertEqual(int(h3.assigned['B_UNK']) % 10, 5)

    def test_inspection_room_stays_empty_and_clean_for_deadline_plus_holding_duration(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            srv = MockHotelServer()
            # Guest occupies 203; 204 is clean for relocation; 201 is dirty
            srv.rooms[5]['clean'] = False  # 201 dirty
            srv.add_booking({'booking_id': 'g_occ', 'room_type': 'double', 'step_free': False})
            srv.arrive('g_occ')
            h = self._make_hotel(srv.opener, tmp)
            h.tick()
            self.assertEqual(h.assigned['g_occ'], '203')

            # Inspection notice: 203 must be empty and clean by 07:00 for 30 minutes (until 07:30)
            srv.send_notice('Room 203 must be empty and clean by 07:00 for 30 minutes for fire inspection', deadline='07:00')
            # Simulate 203 becoming dirty upon occupant relocation
            srv.rooms[7]['clean'] = False  # 203 dirty when vacated
            h.tick()

            # g_occ relocated out of 203 into 204; 203 blocked until 07:30 AND prioritized for cleaning despite block!
            self.assertEqual(h.assigned['g_occ'], '204')
            self.assertIn('203', h.blocked)
            self.assertEqual(h.temp_room_blocks_until.get('203'), 7 * 60 + 30)
            self.assertIn(203, [c['room'] for c in srv.cleans])

            # Advance 35m -> 06:35: 203 finishes cleaning (clean and empty well before 07:00!)
            srv.advance(35)
            h.tick()
            r203 = next(r for r in srv.rooms if r['room'] == 203)
            self.assertTrue(r203['clean'])
            self.assertIsNone(r203['occupied_by'])

            # Advance to 07:10 (past 07:00 deadline, inside 30-min holding duration until 07:30!)
            srv.advance(35)
            srv.add_booking({'booking_id': 'g_new', 'room_type': 'double', 'step_free': False})
            srv.arrive('g_new')
            h.tick()
            # 203 must STILL remain empty and clean during holding period!
            self.assertNotEqual(h.assigned.get('g_new'), '203')
            self.assertIn('203', h.blocked)

            # Advance to 07:35 (past 07:30 = deadline + holding duration) -> 203 unblocked!
            srv.advance(25)
            h.tick()
            self.assertNotIn('203', h.blocked)

    def test_practice2_companion_upgrade_and_paraphrased_comments(self) -> None:
        r101 = dict(room=101, floor=1, type='single', occupied_by=None, clean=True, cleaner_inside=False)
        r203 = dict(room=203, floor=2, type='double', occupied_by=None, clean=True, cleaner_inside=False)
        r405 = dict(room=405, floor=4, type='family', occupied_by=None, clean=True, cleaner_inside=False)

        # Companion joining + bigger bed comment on single booking -> must NOT accept single 101, requires >= double
        companion_req = {'booking_id': 'B5062', 'room_type': 'single', 'step_free': False, 'comment': 'My sister is joining me now, so we need a bigger bed than I booked.'}
        self.assertEqual(analyze_booking(companion_req).min_rank, 2)
        self.assertFalse(suitable(companion_req, r101))
        self.assertTrue(suitable(companion_req, r203))

        # Paraphrased variations
        partner = {'room_type': 'single', 'comment': 'My partner is coming with me, can we get a larger bed?'}
        self.assertFalse(suitable(partner, r101))
        self.assertTrue(suitable(partner, r203))

        bigger_than_double = {'room_type': 'double', 'comment': 'We need a bigger bed than I booked for extra space.'}
        self.assertFalse(suitable(bigger_than_double, r203))
        self.assertTrue(suitable(bigger_than_double, r405))

        friends = {'room_type': 'single', 'comment': 'Two friends are joining us for the weekend.'}
        self.assertEqual(analyze_booking(friends).min_rank, 3)

        # Negation guard: should remain single
        alone = {'room_type': 'single', 'comment': "Just me traveling alone, don't need a bigger bed."}
        self.assertTrue(suitable(alone, r101))

        # Floor range semantics (B5036 & B5024)
        no_heights = {'room_type': 'double', 'comment': 'I am scared of heights, nothing above the second floor please.'}
        self.assertEqual(analyze_booking(no_heights).excluded_floors, {3, 4})
        self.assertTrue(suitable(no_heights, dict(r203, floor=1, room=103)))
        self.assertTrue(suitable(no_heights, r203))
        self.assertFalse(suitable(no_heights, dict(r203, floor=3, room=303)))

        high_noise = {'room_type': 'double', 'comment': 'Street noise keeps me awake, so please put us on floor 3 or higher.'}
        self.assertEqual(analyze_booking(high_noise).excluded_floors, {1, 2})
        self.assertFalse(suitable(high_noise, r203))
        self.assertTrue(suitable(high_noise, dict(r203, floor=3, room=303)))
        self.assertTrue(suitable(high_noise, dict(r203, floor=4, room=403)))

        # Paraphrased mobility
        elderly = {'room_type': 'single', 'step_free': False, 'comment': 'My elderly mother struggles with stairs.'}
        self.assertTrue(suitable(elderly, r101))
        self.assertFalse(suitable(elderly, dict(r101, floor=2, room=201)))

    def test_practice2_immediate_allocation_with_paged_503_bookings_and_notice(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            srv = MockHotelServer()
            # Occupy 101..104 so ONLY 105 (floor 1 family) is free for step_free guest B5052
            for rid, bid in [(101, 'B4944'), (102, 'B5015'), (103, 'B4935'), (104, 'B5007')]:
                srv.add_booking({'booking_id': bid, 'room_type': 'single' if rid in (101, 102) else 'double', 'step_free': rid in (102, 104)}, emit_event=False)
                room_obj = next(r for r in srv.rooms if r['room'] == rid)
                room_obj['occupied_by'] = bid
            # Add 28 more bookings across 4 pages + B5052
            for i in range(28):
                srv.add_booking({'booking_id': f'B40{i:02d}', 'room_type': 'single'}, emit_event=False)
            srv.add_booking({'booking_id': 'B5052', 'room_type': 'single', 'step_free': True, 'comment': 'Looking forward to it!'}, emit_event=False)
            srv._snapshot_bookings()
            srv.advance(65)

            fail_bookings_p2_once = True

            def paged_503_opener(req: Any, timeout: float = 8.0) -> FakeHTTPResponse:
                nonlocal fail_bookings_p2_once
                if req.get_method() == 'GET' and '/bookings' in req.full_url:
                    qs = parse_qs(urlparse(req.full_url).query)
                    page = int(qs.get('page', ['1'])[0])
                    if page == 2 and fail_bookings_p2_once:
                        fail_bookings_p2_once = False
                        raise make_http_error(503, '{"error":"The hotel system is not responding."}')
                    all_b = list(srv.bookings_live.values())
                    chunk = all_b[(page - 1) * 8 : page * 8]
                    pages = (len(all_b) + 7) // 8
                    return FakeHTTPResponse({'hotel_time': format_hotel_time(srv.now), 'bookings': chunk, 'page': page, 'pages': pages})
                return srv.opener(req, timeout=timeout)

            h = self._make_hotel(paged_503_opener, tmp)
            h.tick()  # Tick 1 loads initial bookings
            srv.advance(15)
            # In the SAME tick, B5052 arrives AND notice E38 arrives requesting relocation of 101 & 103
            srv.arrive('B5052')
            srv.send_notice('A safety inspector is coming. Rooms 101 and 103 must be empty and clean at 17:02 and stay that way for one hour. Guests in those rooms need to be moved.', deadline='17:02')
            h.tick()

            # B5052 MUST be immediately assigned 105 (not starved behind relocations/paged bookings!)
            self.assertEqual(h.assigned.get('B5052'), '105')
            self.assertNotIn('B5052', h.expired_wait)
            # Relocations also completed in the same tick
            self.assertNotIn(h.assigned.get('B4944'), ('101', '103'))
            self.assertNotIn(h.assigned.get('B4935'), ('101', '103'))
            # Notice E38 duration ("for one hour" at 17:02 -> blocked until 18:02)
            self.assertEqual(h.temp_room_blocks_until.get('101'), 18 * 60 + 2)
            self.assertEqual(h.temp_room_blocks_until.get('103'), 18 * 60 + 2)

    def test_practice2_context_aware_replies_and_non_idempotent_uncertain_reply_repair(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            srv = MockHotelServer()
            srv.add_booking({'booking_id': 'b1', 'guest': 'Guest One', 'room_type': 'single'})
            srv.arrive('b1')

            # Context-aware reply text check
            plumb_txt = compose_reply(['room_problem'], 'The shower has no hot water!', booking={'guest': 'Alex Smith'}, room='302')
            self.assertIn('Alex', plumb_txt)
            self.assertIn('302', plumb_txt)
            self.assertIn('plumbing/water', plumb_txt)
            wifi_txt = compose_reply(['amenities', 'question'], 'What is the Wi-Fi password and breakfast time?')
            self.assertIn('Wi-Fi', wifi_txt)
            self.assertIn('breakfast', wifi_txt)

            # Mid-flight TimeoutError on /reply and /repair must NOT blindly re-POST (no undocumented idempotency!)
            srv.send_message('m_drop', 'b1', 'What time is check-out?')
            srv.send_message('m_503', 'b1', 'My sister is joining me, we need a bigger bed!')
            srv.send_message('m_ok', 'b1', 'Radiator is cold in my room')

            drop_reply_once = True
            fail_503_once = True
            drop_repair_once = True

            def selective_opener(req: Any, timeout: float = 8.0) -> FakeHTTPResponse:
                nonlocal drop_reply_once, fail_503_once, drop_repair_once
                if req.get_method() == 'POST':
                    body = json.loads(req.data.decode('utf-8'))
                    if '/reply' in req.full_url:
                        if body.get('message_id') == 'm_drop' and drop_reply_once:
                            drop_reply_once = False
                            raise TimeoutError('mid-flight timeout on /reply')
                        if body.get('message_id') == 'm_503' and fail_503_once:
                            fail_503_once = False
                            raise make_http_error(503, '{"error":"The hotel system is not responding."}')
                    if '/repair' in req.full_url and drop_repair_once:
                        drop_repair_once = False
                        raise TimeoutError('mid-flight timeout on /repair')
                return srv.opener(req, timeout=timeout)

            h = self._make_hotel(selective_opener, tmp)
            h.tick()
            # m_ok replied; m_drop & repair tracked uncertain; m_503 tracked transient 503
            self.assertIn('m_ok', h.replied)
            self.assertIn('reply:m_drop', h.uncertain_actions)
            self.assertIn('reply:m_503', h.uncertain_actions)

            h.tick()
            # m_503 (explicit 503) safely retried and succeeded; m_drop (true mid-flight timeout) held without blind duplicate POST!
            self.assertIn('m_503', h.replied)
            self.assertNotIn('m_drop', h.replied)
            self.assertTrue(h.messages['m_drop'].uncertain_hold)
            self.assertEqual(len(srv.repair_calls), 0)  # repair not blindly duplicated mid-flight!
            # Check m_503 also updated booking comment for room allocation!
            self.assertEqual(analyze_booking(h.book['b1']).min_rank, 2)

    def test_wheelchair_comment_and_pending_relocation_with_temp_block_expiry(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            srv = MockHotelServer()
            # Make floor-1 rooms dirty except 101 and 105 (clean), and 203 clean; B7041 has step_free=False + wheelchair comment
            for r in srv.rooms:
                if r['room'] in (102, 103, 104, 201, 202, 204, 205, 301, 302, 303, 304, 305, 401, 402, 403, 404, 405):
                    r['clean'] = False
            srv.add_booking({
                'booking_id': 'B7041',
                'room_type': 'family',
                'children': 1,
                'step_free': False,
                'comment': 'My father uses a wheelchair.',
            })
            srv.arrive('B7041')
            h = self._make_hotel(srv.opener, tmp)
            h.tick()
            self.assertEqual(h.assigned['B7041'], '105')  # wheelchair -> floor 1 family

            # Now B7042 (single, step_free=True) arrives and takes clean 101 (while 102 is still dirty)
            srv.add_booking({'booking_id': 'B7042', 'room_type': 'single', 'step_free': True})
            srv.arrive('B7042')
            h.tick()
            self.assertEqual(h.assigned['B7042'], '101')

            srv.send_notice('Room 203 unavailable until 07:00 for inspection', deadline='07:00')
            srv.send_notice('Flood in room 101, evacuate guest by 07:00', deadline='07:00')
            h.tick()
            self.assertIn('203', h.blocked)
            self.assertIn('101', h.blocked)
            # B7042 relocation is pending because 102 is still dirty; cleaner starts on 102!
            self.assertIn('B7042', h.pending_relocations)
            srv.advance(35)  # 06:35: 102 finishes cleaning before 07:00 deadline!
            h.tick()
            self.assertEqual(h.assigned['B7042'], '102')
            self.assertNotIn('B7042', h.pending_relocations)
            self.assertIn('203', h.blocked)  # still blocked until 07:00
            srv.advance(30)  # 07:05: temporary block on 203 expires!
            h.tick()
            self.assertNotIn('203', h.blocked)

    def test_uncertain_post_tracks_individually_reconciles_and_continues_unrelated_work(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            srv = MockHotelServer()
            for r in srv.rooms:
                if r['room'] == 301:
                    r['clean'] = False
            srv.add_booking({'booking_id': 'b_drop', 'room_type': 'single'})
            srv.add_booking({'booking_id': 'b_other', 'room_type': 'double'})
            srv.arrive('b_drop')
            srv.arrive('b_other')
            srv.send_message('m_ok', 'b_other', 'What time is breakfast?')

            drop_mode = 'applied_on_server'  # test 1: server processed POST before connection dropped
            drop_once = True

            def flaky_midflight_opener(req: Any, timeout: float = 8.0) -> FakeHTTPResponse:
                nonlocal drop_once
                if req.get_method() == 'POST' and '/assign' in req.full_url:
                    body = json.loads(req.data.decode('utf-8'))
                    if body.get('booking_id') == 'b_drop' and drop_once:
                        drop_once = False
                        if drop_mode == 'applied_on_server':
                            srv.opener(req, timeout=timeout)  # server actually executed it!
                        raise TimeoutError('socket timed out waiting for POST response')
                return srv.opener(req, timeout=timeout)

            state_path = os.path.join(tmp, 'state.json')
            logger = logging.getLogger('test_uncertain')
            logger.handlers.clear()
            logger.addHandler(logging.NullHandler())
            api = API('secret-key', logger=logger, opener=flaky_midflight_opener)
            h = Hotel(api, state_file=state_path, logger=logger, fresh=True)

            # Tick 1: b_drop POST times out (MUST NOT halt!), while b_other IS assigned, m_ok IS replied, 301 IS cleaned!
            h.tick()
            self.assertIn('assign:b_drop', h.uncertain_actions)
            self.assertIn('b_other', h.assigned)
            self.assertEqual(len(srv.replies), 1)
            self.assertEqual(len(srv.cleans), 1)
            assigns_before_reconcile = len(srv.assigns)

            # Restart from disk: MUST NOT halt, and reconciles b_drop from /rooms with ZERO duplicate POST!
            h2 = Hotel(api, state_file=state_path, logger=logger, fresh=False)
            h2.tick()
            self.assertNotIn('assign:b_drop', h2.uncertain_actions)
            self.assertIn('b_drop', h2.assigned)
            self.assertEqual(len(srv.assigns), assigns_before_reconcile)

            # Now test Case B: server did NOT apply the dropped POST -> reconciles and safely assigns on next tick!
            srv2 = MockHotelServer()
            srv2.add_booking({'booking_id': 'b_drop2', 'room_type': 'single'})
            srv2.arrive('b_drop2')
            drop2_once = True

            def drop_unapplied_opener(req: Any, timeout: float = 8.0) -> FakeHTTPResponse:
                nonlocal drop2_once
                if req.get_method() == 'POST' and '/assign' in req.full_url:
                    body = json.loads(req.data.decode('utf-8'))
                    if body.get('booking_id') == 'b_drop2' and drop2_once:
                        drop2_once = False
                        raise URLError('connection reset before server processed POST')
                return srv2.opener(req, timeout=timeout)

            api2 = API('secret-key-2', logger=logger, opener=drop_unapplied_opener)
            h3 = Hotel(api2, state_file=os.path.join(tmp, 'state2.json'), logger=logger, fresh=True)
            h3.tick()  # drops mid-POST, records uncertain
            self.assertIn('assign:b_drop2', h3.uncertain_actions)
            h3.tick()  # fresh /rooms poll confirms server did NOT apply it, clears lock, and assigns cleanly!
            self.assertNotIn('assign:b_drop2', h3.uncertain_actions)
            self.assertIn('b_drop2', h3.assigned)
            self.assertEqual(len(srv2.assigns), 1)

    def test_practice3_preserves_constrained_floor_and_avoids_b7730_upgrade(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            srv = MockHotelServer()
            # Floor 1 singles occupied (101, 102); floor 2 single 201 blocked/occupied leaving ONLY 202 on floors 1-2!
            srv.add_booking({'booking_id': 'B_F1A', 'room_type': 'single', 'step_free': True}, emit_event=False)
            srv.add_booking({'booking_id': 'B_F1B', 'room_type': 'single', 'step_free': True}, emit_event=False)
            srv.add_booking({'booking_id': 'B_F2A', 'room_type': 'single'}, emit_event=False)
            for rid, bid in [(101, 'B_F1A'), (102, 'B_F1B'), (201, 'B_F2A')]:
                next(r for r in srv.rooms if r['room'] == rid)['occupied_by'] = bid
            # Upcoming expected booking needs single on floor <= 2
            srv.add_booking({
                'booking_id': 'B_LOW',
                'room_type': 'single',
                'step_free': False,
                'comment': 'I am scared of heights, nothing above the second floor please.',
            }, emit_event=False)
            srv.add_booking({'booking_id': 'B_REG', 'room_type': 'single', 'step_free': False}, emit_event=False)
            srv._snapshot_bookings()
            srv.advance(65)

            # Unconstrained guest arrives first
            srv.arrive('B_REG')
            h = self._make_hotel(srv.opener, tmp)
            h.tick()
            # Must preserve 202 for B_LOW and assign unconstrained B_REG to floor 3/4 single (not 202 or 104!)
            self.assertNotEqual(h.assigned.get('B_REG'), '202')
            self.assertIn(int(h.assigned['B_REG']) % 10, (1, 2))
            self.assertGreaterEqual(int(h.assigned['B_REG']) // 100, 3)

            # Now B_LOW arrives and gets exact single 202 without unnecessary upgrade to double 104!
            srv.arrive('B_LOW')
            h.tick()
            self.assertEqual(h.assigned.get('B_LOW'), '202')

    def test_practice3_reduces_idle_polling_and_ignores_background_bookings_503(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            srv = MockHotelServer()
            for i in range(12):
                srv.add_booking({'booking_id': f'BG_{i}', 'room_type': 'single'}, emit_event=False)
            srv._snapshot_bookings()
            srv.advance(65)

            counts = {'events': 0, 'rooms': 0, 'bookings_p2': 0}
            fail_bg_p2 = False
            req_trace: list[str] = []

            def counting_503_opener(req: Any, timeout: float = 8.0) -> FakeHTTPResponse:
                parsed = urlparse(req.full_url)
                path = parsed.path.replace('/api/hotel/v1', '')
                qs = parse_qs(parsed.query)
                req_trace.append(f'{req.get_method()} {path}')
                if req.get_method() == 'GET':
                    if path == '/events':
                        counts['events'] += 1
                    elif path == '/rooms':
                        counts['rooms'] += 1
                    elif path == '/bookings':
                        page = int(qs.get('page', ['1'])[0])
                        if page == 2 and fail_bg_p2:
                            counts['bookings_p2'] += 1
                            raise make_http_error(503, '{"error":"The hotel system is not responding."}')
                        all_b = list(srv.bookings_live.values())
                        chunk = all_b[(page - 1) * 8 : page * 8]
                        return FakeHTTPResponse({'hotel_time': format_hotel_time(srv.now), 'bookings': chunk, 'page': page, 'pages': 2})
                return srv.opener(req, timeout=timeout)

            h = self._make_hotel(counting_503_opener, tmp)
            h.tick()  # Tick 1 loads initial bookings
            fail_bg_p2 = True

            # Run 6 idle ticks across 60 hotel minutes (crosses 45m bookings refresh interval -> page 1 then page 2)
            for _ in range(6):
                srv.advance(10)
                h.tick()

            # Idle ticks must NOT hit /rooms on every tick, and background 503 page=2 uses max_retries=0 (no 4-attempt spin!)
            self.assertLess(counts['rooms'], counts['events'])
            self.assertEqual(counts['bookings_p2'], 1)

            # Arrival sees /events FIRST (not blocked behind /status!) and assigns immediately!
            req_trace.clear()
            srv.arrive('BG_1')
            h.tick()
            self.assertIn('BG_1', h.assigned)
            self.assertLess(req_trace.index('POST /assign'), req_trace.index('GET /status'))

    def test_practice3_safety_hazard_repair_and_paraphrased_message_topics(self) -> None:
        # 1) Safety hazards involving room defects trigger BOTH safety AND room_problem (repair + escalation)
        for txt in (
            'Sparks are coming from the wall outlet!',
            'The smoke alarm keeps beeping loudly in here.',
            'There is broken glass and the door handle came off.',
        ):
            topics = classify(txt)
            self.assertIn('safety', topics)
            self.assertIn('room_problem', topics)
            self.assertTrue(should_escalate(topics))
            self.assertTrue(set(topics).issubset(ALLOWED_REPLY_TOPICS_SET))

        # 2) Paraphrased messages do not fall through to bare generic 'question'
        self.assertIn('early_checkin', classify_detailed('Could we get into our room earlier than 3pm?'))
        self.assertIn('early_checkin', classify('Could we get into our room earlier than 3pm?'))
        self.assertIn('late_arrival', classify('We missed our flight and won\'t arrive until 11pm tonight.'))
        self.assertIn('lost_property', classify('Think I left my charger in the room after checking out.'))
        self.assertIn('room_problem', classify('The bedside lamp stopped working yesterday.'))
        self.assertIn('amenities', classify_detailed('Is there a gym or airport shuttle available?'))
        self.assertIn('hotel facilities', compose_reply(['amenities'], 'Is there a gym or airport shuttle?').lower())

        # 3) Contrast clause: positive problem after negated clause STILL detects room_problem; pure negation stays false
        self.assertIn('room_problem', classify('The Wi-Fi is working fine, but the shower stopped working.'))
        self.assertNotIn('room_problem', classify('Nothing is broken, just asking about parking?'))

        # 4) End-to-end: safety hazard in occupied room 303 queues & dispatches /repair immediately alongside urgent reply
        with tempfile.TemporaryDirectory() as tmp:
            srv = MockHotelServer()
            next(r for r in srv.rooms if r['room'] == 303)['occupied_by'] = 'B_SAFE'
            srv.add_booking({'booking_id': 'B_SAFE', 'guest': 'Jordan Lee', 'room_type': 'double'}, emit_event=False)
            srv.send_message('m_spark', 'B_SAFE', 'Sparks are coming from the bedside socket!', is_safety=True)
            srv.send_message('m_early', 'B_SAFE', 'Can I also drop bags early next stay?', is_safety=False)
            h = self._make_hotel(srv.opener, tmp)
            h.tick()
            self.assertEqual(len(srv.repair_calls), 1)
            self.assertEqual(srv.repair_calls[0]['room'], 303)
            self.assertTrue(any(r['message_id'] == 'm_spark' and r['escalate'] and 'room_problem' in r['topics'] for r in srv.replies))

        # 5) Direct SSLCertVerificationError fails fast with APITLSError (0 retries)
        attempts = 0

        def direct_tls_fail(req: Any, timeout: float = 8.0) -> FakeHTTPResponse:
            nonlocal attempts
            attempts += 1
            raise ssl.SSLCertVerificationError(1, 'certificate verify failed')

        api = API('k', opener=direct_tls_fail)
        with self.assertRaises(APITLSError):
            api.get('/status')
        self.assertEqual(attempts, 1)


class FullDaySimulationTests(unittest.TestCase):
    def test_full_simulated_hotel_day_meets_all_slas(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, VirtualClockPatch():
            srv = MockHotelServer()
            # Pre-booked guests
            srv.add_booking({'booking_id': 'g1', 'room_type': 'single', 'step_free': True})
            srv.add_booking({'booking_id': 'g2', 'room_type': 'single', 'step_free': False, 'comment': 'High floor quiet please'})
            srv.add_booking({'booking_id': 'g3', 'room_type': 'double', 'step_free': False})
            srv.add_booking({'booking_id': 'g4', 'room_type': 'single', 'step_free': False, 'comment': 'Traveling with kids, need crib'})
            srv._snapshot_bookings()

            logger = logging.getLogger('sim_test')
            logger.handlers.clear()
            logger.addHandler(logging.NullHandler())
            clock = HotelClock()
            api = API('sim-key', clock=clock, logger=logger, opener=srv.opener)
            h = Hotel(
                api,
                state_file=os.path.join(tmp, 'state.json'),
                blocked_file=os.path.join(tmp, 'blocked.json'),
                notice_file=os.path.join(tmp, 'notice.txt'),
                commands_file=os.path.join(tmp, 'cmds.json'),
                logger=logger,
                fresh=True,
            )

            for minute in range(0, 400, 5):
                if minute == 10:
                    srv.arrive('g1')
                    srv.arrive('g2')
                elif minute == 30:
                    srv.arrive('g3')
                    srv.arrive('g4')
                    srv.send_message('m_leak', 'g3', 'Sink is leaking in our room', is_safety=False)
                elif minute == 60:
                    srv.send_message('m_refund', 'g2', 'It was noisy, I want compensation', is_safety=False)
                    srv.send_message('m_smoke', 'g1', 'We smell gas near the door!', is_safety=True)
                elif minute == 100:
                    srv.checkout('g2')
                    srv.checkout('g3')
                elif minute == 120:
                    # Walk-in created and arrives before /bookings catches up
                    srv.add_booking({'booking_id': 'g5', 'room_type': 'double', 'step_free': True})
                    srv.arrive('g5')
                elif minute == 180:
                    srv.send_notice('Room 204 out of service for painting')

                h.tick()
                srv.advance(5)

            srv.finished = True
            self.assertFalse(h.tick())

            self.assertEqual(srv.sla_failures, [])
            self.assertEqual(int(h.assigned['g1']) // 100, 1)  # floor 1
            self.assertEqual(int(h.assigned['g4']) % 10, 5)    # crib -> family room
            self.assertEqual(int(h.assigned['g5']) // 100, 1)  # floor 1 step-free
            self.assertIn('204', h.blocked)
            self.assertEqual(len(srv.replies), 3)
            # Verify escalation only on refund and safety
            escalated = {r['message_id']: r['escalate'] for r in srv.replies}
            self.assertFalse(escalated['m_leak'])
            self.assertTrue(escalated['m_refund'])
            self.assertTrue(escalated['m_smoke'])
            # All dirty rooms cleaned
            self.assertEqual(len(srv.dirty_start), 0)


if __name__ == '__main__':
    unittest.main()
