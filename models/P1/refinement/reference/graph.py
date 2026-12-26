"""R1 finite projection over one teaching account. Stdlib only, no curator model.
Run: python3 -ISB graph.py > graph.json
"""
from collections import Counter, defaultdict, deque
from dataclasses import asdict, dataclass, replace
import json


@dataclass(frozen=True)
class World:
    # Initial state starts just after an authorized, committed refund_prepare.
    case: str = 'R'                  # buyer database
    seen: int = 276
    cold: bool = False              # Recovery.live is false
    phase: int = 0                  # before pickup, after pickup, past query deadline
    hand: bool = False              # buyer has volatile return of release
    out: int = 0                    # actual transmissions, not book.sends
    in_flight: int = 0              # includes at most one duplicate
    tx: str = '-'                   # r = received; w = staged and last check passed
    posts: int = 0                  # count of committed credit transactions
    posted: int = 276
    q: str = '-'                    # status channel, not visible in local journal
    copies: int = 0                 # status request copies waiting for inspection


@dataclass(frozen=True)
class Policy:
    duplicate_q: bool = False
    ordinal: bool = False
    escape: bool = False            # diagnostic only, exposes prepared body


def must(test, reason):
    if not test:
        raise AssertionError(reason)


def can_release(s):
    return s.case == 'R' and not s.cold and s.phase == 0


def read_eligible(s, policy):
    return s.cold and s.case == 'U' and s.phase < (1 if policy.ordinal else 2)


def customer(s):
    # Durable customer projection, plus hot/cold session. The clock can be
    # compared separately. 'sends' is 1 from the moment of release commit.
    return s.case, s.cold, int(s.case != 'R'), s.seen


def enabled(s, policy):
    """Partial, labelled transitions. Omissions are unavailable inputs.
    Explicit self-loops distinguish handled refusals and passive reads.
    """
    def move(**kw):
        return replace(s, **kw)

    yield 'inspect', s
    # Lost volatile returns (including a checked but uncommitted answer).
    q = 'cut' if s.q == 'hand' else 'crashed' if s.q == 'checked' else s.q
    yield 'reopen', move(cold=True, hand=False, q=q)
    if s.phase < 2:
        yield ('pickup' if s.phase == 0 else 'deadline'), move(phase=s.phase + 1)

    if can_release(s):
        yield 'release_commit', move(case='U', hand=True)
    else:
        yield 'release_denied', s

    if s.hand and not s.out:
        yield 'send', move(hand=False, out=1, in_flight=1)
        yield 'send_with_duplicate', move(hand=False, out=1, in_flight=2)
    if policy.escape and s.case == 'R' and not s.out and not s.cold and not s.phase:
        # Diagnostic edge. No claim that a UI actually calls it.
        yield 'export_prepared', move(out=1, in_flight=1)
    if s.in_flight:
        yield 'lose_credit', move(in_flight=s.in_flight - 1)
        if s.tx == '-':
            yield 'deliver_credit', move(in_flight=s.in_flight - 1, tx='r')
    if s.tx == 'r':
        if s.phase:
            yield 'validation_denied', move(tx='-')
        elif s.posts:
            yield 'same_body_replay', move(tx='-')
        else:
            yield 'bank_refuses', move(tx='-')
            yield 'bank_approves_and_stages', move(tx='w')
    if s.tx == 'w':
        # Only successful exit from owner transaction changes posted balance.
        yield 'rollback', move(tx='-')
        yield 'bank_commit', move(tx='-', posts=s.posts + 1, posted=s.posted + 134)

    if read_eligible(s, policy):
        yield 'lookup_refused', s
        yield 'lookup_authorized', move(case='P', q='hand')
    elif s.cold:
        yield 'lookup_blocked', s
    if s.q == 'hand':
        yield 'send_query', move(q='in_transit', copies=1)
        if policy.duplicate_q:
            yield 'send_query_with_duplicate', move(q='in_transit', copies=2)
    # Serial delivery. A second copy is an earlier copy by the transport.
    # No new query is authorized in P. On settlement we ignore surplus traffic.
    if s.copies and s.q not in ('reply', 'checked'):
        yield 'lose_query', move(q='lost_request', copies=s.copies - 1)
        if s.phase >= 2:
            yield 'query_expired', move(q='expired_request', copies=s.copies - 1)
        elif not s.posts:
            yield 'no_original_evidence', move(q='absent', copies=s.copies - 1)
        else:
            yield 'read_original', move(q='reply', copies=s.copies - 1)
    if s.case == 'P':
        yield 'reject_unrelated', s
    if s.q == 'reply':
        yield 'lose_reply', move(q='lost_reply')
        if s.phase == 2:
            yield 'late_reject', move(q='expired_answer')
        else:
            yield 'validate_reply', move(q='checked')
    if s.q == 'checked':
        yield 'save_rollback_and_discard', move(q='discarded')
        yield 'save_commit', move(case='S', seen=410, q='done', copies=0)


def check(s, event, t, policy):
    must(t.posts == s.posts + int(event == 'bank_commit'), 'commit accounting')
    must(0 <= t.posts <= 1 and t.posted == 276 + 134*t.posts, 'conservation')
    must(t.out == s.out + int(event in ('send', 'send_with_duplicate', 'export_prepared'))
         and t.posts <= t.out <= 1, 'physical handoff')
    if not policy.escape:
        must(t.out <= int(t.case != 'R'), 'handoff requires buyer release')
    if event == 'bank_commit':
        must(s.tx == 'w' and s.posts == 0, 'separate bank acceptance')
    if event in ('inspect', 'reopen'):
        must((s.case, s.seen, s.posts, s.posted, s.out, s.in_flight, s.tx, s.copies) ==
             (t.case, t.seen, t.posts, t.posted, t.out, t.in_flight, t.tx, t.copies),
             'passive operation changed durable accounting or transport')
        must(not can_release(t) or can_release(s), 'release authority regained')
    if t.case == 'S':
        must(t.posts == 1 and t.seen == 410 and t.q == 'done', 'unbacked terminal')
        if s.case != 'S':
            must(event == 'save_commit' and s.case == 'P' and s.q == 'checked', 'save gate')
    else:
        must(t.seen == 276 and s.case != 'S', 'projection or rollback')
    if t.q == 'checked' and s.q != 'checked':
        must(s.q == 'reply' and s.phase < 2 and event == 'validate_reply', 'time of acceptance')
    if s.case != 'P' and t.case == 'P':
        must(event == 'lookup_authorized' and read_eligible(s, policy), 'lookup gate')
    if s.q != t.q and event != 'reopen':
        must((s.posted, s.posts, s.out, s.tx, s.in_flight, can_release(s)) ==
             (t.posted, t.posts, t.out, t.tx, t.in_flight, can_release(t)), 'status side effect')


def walk(policy, start=World()):
    paths = {start: ()}
    queue = deque([start])
    edges = {}
    while queue:
        here = queue.popleft()
        arcs = list(enabled(here, policy))
        must(len(arcs) == len(dict(arcs)), 'label ambiguity')
        edges[here] = dict(arcs)
        for event, there in arcs:
            check(here, event, there, policy)
            if there not in paths:
                paths[there] = paths[here] + (event,)
                queue.append(there)
    return paths, edges


def preimage(edges):
    previous = defaultdict(set)
    success = set()
    for state, steps in edges.items():
        if state.case == 'S':
            success.add(state)
        for t in steps.values():
            previous[t].add(state)
    work = deque(success)
    while work:
        for s in previous[work.popleft()] - success:
            success.add(s)
            work.append(s)
    return success


def compare(policy):
    paths, edges = walk(policy)
    winning = preimage(edges)
    occurrences = sum(map(len, edges.values()))
    changed = sum(t != s for s, e in edges.items() for t in e.values())
    events = set(e for arcs in edges.values() for e in arcs)
    # Compare only the common projection (ready, unknown, pending, settled;
    # session; journal count; posts; certified balance).
    observations = sorted({customer(s)+(s.posts,) for s in paths})
    totals = Counter(s.case for s in paths)
    no_path = Counter(s.case for s in paths if s not in winning)
    useful = Counter(s.q for s in paths if s.case == 'P' and s in winning)
    return dict(policy=asdict(policy), states=len(paths), by_local=totals, labels=len(events),
                enabled=occurrences, changed=changed, explicit_loops=occurrences-changed,
                omitted=len(events)*len(paths)-occurrences, common=observations,
                no_path_to_settled=no_path, pending_with_some_path=useful), paths, edges, winning


def first(paths, pred):
    state = next(s for s in paths if pred(s))
    return dict(path=paths[state], end=asdict(state))


def output():
    single, p, e, can = compare(Policy())
    duplicate, pd, ed, cd = compare(Policy(duplicate_q=True))
    ordinal, po, eo, co = compare(Policy(ordinal=True))
    cases = {}
    cases['ready_cold'] = first(p, lambda s:s.cold and s.case=='R')
    cases['cut_after_release'] = first(p, lambda s:s.cold and s.case=='U' and not s.out)
    cases['posted_reply_lost'] = first(p, lambda s:s.cold and s.case=='U' and s.posts==1)
    cases['prior_to_bank_commit'] = first(p, lambda s:s.cold and s.case=='P' and s.q=='absent' and s.tx=='w')
    cases['lost_no_copy'] = first(p, lambda s:s.q=='lost_reply' and s not in can)
    cases['lost_with_copy'] = first(pd, lambda s:s.q=='lost_reply' and s in cd)
    cases['expired_answer'] = first(p, lambda s:s.q=='expired_answer')
    cases['issued_no_query'] = first(p, lambda s:s.q=='cut')
    cases['current_status_after_pickup'] = first(p, lambda s:s.q=='reply' and 'pickup' in p[s] and p[s].index('pickup')<p[s].index('lookup_authorized'))
    timely = next(s for s in p if s.q=='reply' and not s.phase)
    suffix = ('pickup','validate_reply','save_commit')
    delayed = timely
    for event in suffix:
        delayed = e[delayed][event]
    must(delayed.case=='S' and delayed.phase==1, 'delayed but timely reply')
    cases['late_valid'] = dict(path=p[timely]+suffix,end=asdict(delayed))
    cases['authorization_sampling'] = first(p, lambda s:s.posts==1 and 'pickup' in p[s] and p[s].index('pickup')<p[s].index('bank_commit'))
    cases['post_validation_boundary'] = first(p, lambda s:s.case=='S' and 'deadline' in p[s] and p[s].index('deadline')<p[s].index('save_commit'))
    cases['buyer_rollback'] = first(p, lambda s:s.q=='discarded' and s not in can)
    cases['buyer_crash'] = first(p, lambda s:s.q=='crashed' and s not in can)
    cases['settled'] = first(p, lambda s:s.case=='S')
    a,b = [World(**cases[k]['end']) for k in ('cut_after_release','posted_reply_lost')]
    must(customer(a)==customer(b) and a.phase==b.phase and (a.posts,b.posts)==(0,1), 'customer histories')
    # Same customer projection, same absence of a usable answer, different futures.
    n,m = [World(**cases[k]['end']) for k in ('lost_no_copy','lost_with_copy')]
    must(customer(n)==customer(m) and n.phase==m.phase and n.posts==m.posts==1 and n not in can and m in cd, 'residual query')
    cases['finish_after_reply_loss'] = first(walk(Policy(duplicate_q=True),m)[0],lambda s:s.case=='S')
    # Request overtakes the credit transaction. A pending duplicate may read after it.
    pre = World(**cases['prior_to_bank_commit']['end'])
    must(pre not in can and e[pre]['bank_commit'].posts==1,'early absence is final for this query only')
    pre2 = replace(pre,copies=1)
    must(pre2 in pd and pre2 in cd,'early absence with a delayed request copy')
    cases['early_empty_then_second_copy'] = dict(prefix=pd[pre2],suffix=first(walk(Policy(duplicate_q=True),pre2)[0],lambda s:s.case=='S'))
    same = next(s for s in p if s.phase==1 and s.cold and s.case=='U' and s.posts==1)
    must(same in eo and 'lookup_authorized' in e[same] and 'lookup_authorized' not in eo[same], 'profile distinction')
    cases['profile_fork'] = dict(path=p[same], lookup_at_equal_inputs={'plain':True,'ordinal':False})
    # One-step extensions include replays that return an answer but no extra posting.
    for event in ('rollback','same_body_replay','bank_refuses','lookup_blocked'):
        s = next(s for s in e if event in e[s] and (event!='lookup_blocked' or s.q=='lost_reply'))
        cases[event] = dict(path=p[s]+(event,), end=asdict(e[s][event]))
    cases['prepared_api_only'] = first(walk(Policy(escape=True))[0], lambda s:s.case=='R' and s.posts==1)
    must(not any(s.case=='R' and s.posts==1 for s in p),'leak in disciplined model')
    must(not any(s.q=='lost_reply' and s in can for s in p),'spontaneous retry')
    # Administrative overlap: transaction and issuance not interchangeable.
    return dict(evidence='Python calculation', assumptions='../README.md',single=single,
                delayed_query_copy=duplicate,ordinal=ordinal,cases=cases)


if __name__ == '__main__':
    print(json.dumps(output(), ensure_ascii=False, indent=2))
