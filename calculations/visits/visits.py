"""Check representative allocation and scores on the indicated finite sample."""
from itertools import product


def u(x):
    return (3*x+1)//2 if x % 2 else x//2


def visits(x):
    path = {}
    while x not in path:
        path[x] = len(path)
        x = u(x)
    assert 1 in path and 2 in path
    return path


def batch():
    small = range(1, 81)
    sample = range(1, 641)
    paths = {x: visits(x) for x in sample}
    for t in (1, 2, 3, 4, 12, 32):
        # Each alternative label is a genuine source, even before a common
        # point is observed. Never reuse a sample between two low labels.
        rows = {x: {a for a, j in paths[x].items() if j <= t} for x in sample}
        def seen(x, y):
            return not rows[x].isdisjoint(rows[y])
        def score(a, b):
            return int(seen(a, b)) * (1 + (len(paths[a]) <= t))
        choices = {x: [a for a in sample if seen(x, a)] for x in small}
        owners = {}
        def augment(x, used):
            for a in choices[x]:
                if a in used:
                    continue
                used.add(a)
                if a not in owners or augment(owners[a], used):
                    owners[a] = x
                    return True
            return False
        m = 0
        while True:
            before = owners.copy()
            if not all(augment(x, set()) for x in small):
                owners = before
                break
            m += 1
        group = {x: [a for a, z in owners.items() if z == x] for x in small}
        assert m and all(len(group[x]) == m for x in small)
        assert all(seen(x, a) for a, x in owners.items())
        missed = [(x, y) for x, y in product(small, repeat=2)
                  if paths[x].get(y, -1) > 3*t]
        charges = {(a, b) for x, y in missed for a in group[x] for b in group[y]}
        assert len(charges) == len(missed)*m*m and all(score(a, b) < 2 for a, b in charges)
        gap = sum(2-score(a, b) for a, b in product(sample, repeat=2))
        assert len(charges) <= gap
        print('horizon', t, 'copies', m, 'late pairs', len(missed),
              'accounted', len(charges), 'observed gap', gap)


if __name__ == "__main__":
    batch()
