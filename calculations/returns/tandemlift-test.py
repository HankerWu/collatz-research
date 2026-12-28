"""Count first returns of two synchronised width-three columns using exact integers."""
from collections import defaultdict
from fractions import Fraction
from math import gcd


if not __debug__:
    raise SystemExit('Run without -O')


def word(n):
    """A whole interval of slopes and a whole half-open interval of phases."""
    rows = []
    assert n in (306, 359)
    for slope in (Fraction(1054, 665), Fraction(1539, 971)):
        cut = 485 - 306*slope
        upper = 53*slope - 84
        assert 0 < cut < upper < 1
        lo, hi = (0, cut) if n == 359 else (cut, upper)
        m = []
        for j in range(n+1):
            k = int(lo+j*slope)
            assert k <= lo+j*slope < hi+j*slope <= k+1
            m.append(k)
        rows.append(m)
    assert rows[0] == rows[1]
    return [j-i for i, j in zip(rows[0], rows[0][1:])]


def next_rows(v, w, gap, b):
    t = 3*gap + 2**w - 2**v
    if t % 2**b:
        return
    d = t // 2**b
    if d >= 0:
        return
    for x in range(max(0, v+1-b), 4):
        for y in range(max(0, w+1-b), 4):
            if (d - 2**y + 2**x) % (2**(1+min(x, y))) == 0:
                yield x, y, d


START, END = (3, 0, 1), (0, 3, -1)


def count(n):
    schedule = word(n)
    # Keep one concrete witness for each state, without collapsing its weight.
    counts = {START: 1}
    paths = {START: 0}
    for j, b in enumerate(schedule):
        assert b in (1, 2)
        more, witnesses = defaultdict(int), {}
        for p, weight in counts.items():
            for q in next_rows(*p, b):
                if q == END and j+1 < n:
                    continue
                more[q] += weight
                if q not in witnesses:
                    witnesses[q] = paths[p]*16 + 4*q[0] + q[1]
        counts, paths = more, witnesses
    c, digits = counts[END], paths[END]
    m = sum(schedule)
    assert c**50 > 2**(27*m) and c**50 > 3**(27*n)
    print('PASS first return', n, 'clock', m, 'paths', c)
    pairs = [(3, 0)] + [divmod((digits >> (4*j)) % 16, 4) for j in reversed(range(n))]
    assert pairs[-1] == (0, 3)
    return schedule, pairs


def witness(blocks):
    # An upper slope S/L near log2(3), odd S and coprime S,L.
    L, S = 971, 1539
    assert gcd(S, L) == 1 and 2**S > 3**L
    clock, cols = [0], [(3, 0)]
    gap, carry = 1, 0
    jumps = []
    for turn in range(3):
        t = len(cols)-1
        n = 359 if (S*t) % L < 485*L - 306*S else 306
        steps, pairs = blocks[n]
        if turn % 2:
            pairs = [(w, v) for v, w in pairs]
        assert cols[-1] == pairs[0]
        for b, pair in zip(steps, pairs[1:]):
            v, w = cols[-1]
            x, y = pair
            assert (S*len(cols))//L == clock[-1]+b
            carry = 3*carry + 2**(v+clock[-1])
            gap, rem = divmod(3*gap + 2**w - 2**v, 2**b)
            assert rem == 0 and gap*(-1)**turn < 0
            clock.append(clock[-1]+b)
            cols.append((x, y))
            jumps.append((b+x-v, b+y-w))
        assert gap == (-1)**(turn+1)
    assert len(jumps) == L and clock[-1] == S and carry % 8 == 0
    D = 2**S-3**L
    C = carry//8 - 2**(S-3)
    assert C > 0 and C%2 == 1
    X = Fraction(C, D)
    assert X.denominator > 1 and D % X.denominator == 0
    # Choose an integer in the same word, with terminal low entry odd.
    m = 2**(S+1)
    h = (2**S-C)*pow(3**L, -1, m) % m
    h += 100*L*m
    h += m*((2-h)*pow(m, -1, 3) % 3)
    assert h % 3 == 2
    for start in (X, Fraction(h)):
        a, b = start, 8*start+1
        seen = set()
        for i, (u, v) in enumerate(jumps):
            assert a not in seen and b not in seen and a != b
            seen.update([a,b])
            assert min(u,v)>0
            a, b = (3*a+1)/2**u, (3*b+1)/2**v
            assert all(gcd(z.numerator*z.denominator, 6)==1 for z in (a,b))
            if start == h:
                assert a.denominator == b.denominator == 1
        assert a == 8*b+1
        if start == X:
            assert b == start and len(seen) == 2*L
            print('PASS rational cycle', 2*L, 'denominator bits', X.denominator.bit_length())
        else:
            assert a not in seen and b not in seen
            seen.update([a,b])
            assert len(seen) == 2*L+2 and max(seen) < 16*min(seen)
            print('PASS integer columns', L, 'distinct odd states', len(seen))


if __name__ == '__main__':
    assert 2**1054 < 3**665 and 3**971 < 2**1539
    witness({n:count(n) for n in (306, 359)})
