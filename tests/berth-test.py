"""Exact square-tail cutoff and separate small-depth tests of deep arrivals."""
from collections import defaultdict
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Run without -O")


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def square_tail():
    d, bound = 64, 255
    charge = Q(0)
    min_q = None
    max_first = max_odd = 0
    for v in range(1, bound+1, 2):
        z, t, p = v, 0, 0
        while z != 1:
            assert t < 512
            p += z % 2
            z = step(z)
            t += 1
        max_first = max(max_first, t)
        max_odd = max(max_odd, p)
        assert p <= d
        # Read exactly d odd inputs and stop at the next odd state.
        z, h, odd = v, 0, 0
        while odd < d or z % 2 == 0:
            assert h < 1024
            odd += z % 2
            z = step(z)
            h += 1
        assert z == 1 and h == t+2*(d-p)
        q = Q(1 << h, 3**d)
        assert q > 3
        min_q = q if min_q is None else min(min_q, q)
        charge += (3/q)**2  # z0 = 1 forces e = 0.
    # Even the sum over ALL integers v > bound is <= integral_bound^infty 36/x^2.
    tail = Q(36, bound)
    assert charge < Q(1, 10**7) and charge + tail < Q(1, 4)
    print(f"PASS d={d} odd v=1..{bound}: all reach 1, max first time={max_first}, "
          f"max first odd count={max_odd}, all z0=1")
    print(f"  min q_d={min_q} > 3")
    print(f"  sum 9/q_d^2={charge} < 1/10000000")
    print(f"  total <= small sum + {tail} < 1/4")


def arrivals(limit, targets):
    # All targets exceed 2. Once a path reaches 1 it cannot return to a target.
    table = defaultdict(list)
    for x in range(1, limit+1):
        y, p = x, 0
        for t in range(512):
            if y == 1:
                break
            if y in targets:
                table[y].append((x, t, p))
            p += y % 2
            y = step(y)
        else:
            raise AssertionError(("unresolved", x))
    print(f"PASS independent small-depth samples: every x=1..{limit} reaches 1")
    return table


def projection(n, k, d, row):
    ratio, x, t, p = row
    path = [x]
    for _ in range(t):
        path.append(step(path[-1]))
    odds = [i for i in range(t) if path[i] % 2]
    assert len(odds) == p > k+d and ratio <= 3
    end, start = odds[-k], odds[-k-d]
    e, h = t-end-k, end-start
    offset = (n-1) << e
    z0 = path[end]-offset
    assert 1 << e <= z0 < 1 << (e+1) and z0 % 2
    v = path[start] - ((offset << h)//3**d)
    assert offset % 3**d == 0 and v > 0 and v % 2
    z = v
    for y in path[start:end]:
        assert z % 2 == y % 2
        z = step(z)
    assert z == z0 and (1 << (e+h+1)) > v*3**d
    return v, z0, e


def rankings():
    # These d values deliberately differ from the square-tail cutoff.
    # (n, k, d, expected final price and source leaders, extra final witness)
    cases = [
        (31, 5, 1, [27, 31, 41], (Q(8, 9), 27, 8, 7)),
        (43, 2, 1, [43, 57, 65], None),
        (55, 3, 3, [55, 73, 83], None),
        (79, 4, 1, [79, 105, 119], (Q(64, 27), 187, 10, 7)),
        (271, 4, 3, [271, 361, 379], (Q(1024, 729), 379, 14, 10)),
    ]
    goals = {}
    for n, k, d, _, _ in cases:
        assert (n+1) % (2 << k) == (1 << k) and (n-1) % 3**d == 0
        y = n
        for j in range(1, k+1):
            assert y % 2
            y = step(y)
            assert y > 2
            goals[n, j] = y
        assert y % 2 == 0
    table = arrivals(3*(max(c[0] for c in cases)+1), set(goals.values()))
    for n, k, d, leaders, witness in cases:
        expected = [n, (4*n-1)//3, (3*n+1)//2]
        for j in range(1, k+1):
            y = goals[n, j]
            # Every origin with relative price <= 3 satisfies x <= q*y < 3(n+1).
            # This also covers all origins through the third proposed source.
            assert Q(2, 3)**j*y < n+1 and max(expected) <= 3*(n+1)
            rows = sorted((Q(2**t*3**j, 3**p*2**j), x, t, p)
                          for x, t, p in table[y] if x <= 3*(n+1))
            cheap = [row for row in rows if row[0] <= 3]
            deep = [row for row in cheap if row[3] > j+d]
            shallow = [row for row in rows if row[3] <= j+d]
            assert [r[1] for r in shallow[:3]] == expected
            assert sorted(r[1] for r in shallow)[:3] == expected
            assert [r[1] for r in cheap[:3]] == leaders
            assert sorted(r[1] for r in rows)[:3] == leaders
            for ranked in (rows, shallow):
                assert all(a[0] < b[0] for a, b in zip(ranked[:3], ranked[1:4]))
        assert (deep[0] if deep else None) == witness
        print(f"PASS n={n} k={k} d={d} days=1..{k} both lists: "
              f"bounded={expected} unrestricted={leaders}; "
              f"final target={y} deep with L<=3: {len(deep)}")
        if deep:
            v, z0, e = projection(n, k, d, witness)
            if n == 79:
                assert (v, z0, e) == (3, 5, 2)
            ratio, x, t, p = witness
            print(f"  lowest deep L={ratio} x={x} t={t} p={p}; v={v} z0={z0} e={e}")


if __name__ == "__main__":
    square_tail()
    rankings()
