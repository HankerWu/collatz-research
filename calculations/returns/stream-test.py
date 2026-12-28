"""A uniform bound across clock cuts, with neither crossings nor terminal states fixed."""
from collections import defaultdict
from functools import cache
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit('Run without -O')
here = Path(__file__).parent
rotor = run_path(str(here / 'rotor-test.py'))
bits, base, word, combine, scale = (rotor[k] for k in ('bits', 'base', 'word', 'combine', 'SCALE'))
limit, depth = 48, 8


def legal(v, w, gap):
    return 0 < abs(gap) <= limit and (gap - 2**w + 2**v) % (2**(1+min(v, w))) == 0


states = [(v, w, g) for g in range(1, limit+1)
          for v in range(4) for w in range(4) if legal(v, w, g)]


def orient(p):
    v, w, g = p
    return p if g > 0 else (w, v, -g)


@cache
def moves(p, b):
    v, w, gap = p
    g, rem = divmod(3*gap + 2**w - 2**v, 2**b)
    if rem:
        return ()
    return tuple((x, y, g) for x in range(max(0, v+1-b), 4)
                 for y in range(max(0, w+1-b), 4) if legal(x, y, g))


@cache
def fan(p, schedule):
    d = len(schedule)
    leaves = []

    def walk(q, j, m, carry):
        h = m + bits(q) - bits(p)
        if h >= d:
            t, rem = divmod((base(q) << m) - carry - 3**j * base(p), 1 << bits(p))
            assert rem == 0
            r = t * pow(3**j, -1, 1 << h) % (1 << h)
            leaves.append((orient(q), j, r, h))
            return
        b = schedule[j]
        a = 3*carry + (1 << (m+q[0]))
        for z in moves(q, b):
            assert b + bits(z) > bits(q)
            walk(z, j+1, m+b, a)
    walk(p, 0, 0, 0)
    return tuple(leaves)


def test_clock(n):
    schedule = tuple(word(n))
    m = sum(schedule)
    bounds = [{} for _ in range(n+1)]
    bounds[n] = {p: scale for p in states}
    for i in reversed(range(n)):
        clock = schedule[i:i+depth]
        for p in states:
            values = [(r, h, u) for q, j, r, h in fan(p, clock)
                      if (u := bounds[i+j][q])]
            bounds[i][p] = combine(values, len(clock))
    worst = max(bounds[0].values())
    assert 0 < worst and worst**500 <= scale**500 * 2**(187*m)
    print('PASS whole clock', n, m, 'representatives', len(states),
          'scale', scale, 'depth', depth, 'max numerator', worst,
          'rate <= 187/500', flush=True)


if __name__ == '__main__':
    test_clock(306)
    test_clock(359)
