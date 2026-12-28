"""Upper bounds for the modular additive energy of the two complete return alphabets."""
from collections import defaultdict
from functools import cache
from math import isqrt
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit('Run without -O')
previous = run_path(str(Path(__file__).with_name('tandemlift-test.py')))
word, next_rows, START, END = (previous[k] for k in ('word', 'next_rows', 'START', 'END'))
SCALE = 2**24
DEPTH = 6


def bits(p):
    return 1 + max(p[0], p[1])


def base(p):
    v, w, gap = p
    return 2**v if v >= w else 2**w - gap


def root(n):
    """Smallest integer whose fourth power is at least n."""
    return 1 + isqrt(isqrt(n-1)) if n else 0


def refine(group):
    """Additional low digits of prefixes sharing the same coarse residue."""
    if not group:
        return 0
    if len(group) == 1:
        return group[0][2]
    assert all(h > 0 for _, h, _ in group)
    a, b = (refine([(r//2, h-1, w) for r, h, w in group if r % 2 == j]) ** 2
            for j in (0, 1))
    return root(a*a + 6*a*b + b*b)


def combine(leaves, d):
    groups = defaultdict(list)
    for r, h, w in leaves:
        assert h >= d
        groups[r % (1 << d)].append((r >> d, h-d, w))
    weights = [(i, refine(g)) for i, g in groups.items()]
    if len(weights) < 2:
        return weights[0][1] if weights else 0
    # Sum over the residues of the two pair sums, with multiplicities.
    sums = [0] * (1 << d)
    for i, a in weights:
        for j, b in weights:
            sums[(i+j) % (1 << d)] += a*b
    return root(sum(z*z for z in sums))


@cache
def frontier(p, schedule, d):
    """Stop a path when it has fixed at least d low digits of the free variable."""
    leaves = []
    def walk(q, steps, m, carry):
        h = m + bits(q) - bits(p)
        if h >= d:
            t, rem = divmod((base(q) << m) - carry - 3**steps * base(p), 1 << bits(p))
            assert rem == 0
            r = t * pow(3**steps, -1, 1 << h) % (1 << h)
            leaves.append((q, steps, r, h))
            return
        if q == END or steps == len(schedule):
            return
        b = schedule[steps]
        c = 3*carry + (1 << (m+q[0]))
        for child in next_rows(*q, b):
            assert b + bits(child) > bits(q)
            walk(child, steps+1, m+b, c)
    walk(p, 0, 0, 0)
    return tuple(leaves)


def verify(n):
    schedule = tuple(word(n))
    m = sum(schedule)
    totals = [0]
    for b in schedule:
        totals.append(totals[-1]+b)

    @cache
    def price(p, i):
        if i == n:
            return SCALE if p == END else 0
        if p == END:
            return 0
        d = min(DEPTH, m + bits(END) - totals[i] - bits(p))
        assert d > 0
        leaves = []
        for q, steps, r, h in frontier(p, schedule[i:i+d], d):
            value = price(q, i+steps)
            if value:
                leaves.append((r, h, value))
        return combine(leaves, d)

    u = price(START, 0)
    price.cache_clear()
    assert 0 < u and u**100 <= SCALE**100 * 2**(37*m)
    print('PASS return', n, 'clock', m, 'depth', DEPTH, 'scale', SCALE,
          'fourth-root upper numerator', u, 'exponent <= 37/100', flush=True)
    total = 0
    for initial, final in ((3, 0), (0, 3)):
        length = m + final - initial
        # Both rational endpoints enclose log_2(3).
        for p, q in ((1054, 665), (1539, 971)):
            assert 10000 * abs(p*n-q*length) <= 63*q*length
        # Charge the loss on passing to the physical projection, then
        # normalize by 2^(37*length/100). All comparisons are integral.
        cost = 1
        left = (1000*u)**100 * 2**(25*(4-final))
        right = SCALE**100 * 2**(37*length)
        while left > cost**100 * right:
            cost += 1
        total += cost
        print('PASS physical', length, 'initial level', initial,
              'normalized charge <=', cost, '/ 1000')
    return total


if __name__ == '__main__':
    assert 2**1054 < 3**665 and 3**971 < 2**1539
    total = sum(verify(n) for n in (306, 359))
    assert total*64+2*1000 < 64000
    print('PASS budget', total, '/ 1000 + 2/64 < 1')
