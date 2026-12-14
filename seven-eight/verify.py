"""Standalone finite check. Python 3.10+, no packages, files, or network needed."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

GRID = tuple(product(range(5), repeat=2))
BORDER = ((0, 0), (1, 0), (0, 1), (3, 0), (0, 3))
INSIDE = ((1, 1), (2, 2), (4, 1), (1, 4))
FIXED = BORDER + ((1, 1), (4, 1), (1, 4))


def check(ok, claim):
    if not ok:
        raise ValueError(claim)


def tables():
    """Bottom-up closure including terms of unbounded size at each fixed depth."""
    old = set()
    for depth in range(3):
        pool = {(0,) * len(GRID), *zip(*GRID)}
        pool.update(tuple(x + 1 for x in t) for t in old)
        done = set()
        while pool:
            a = pool.pop()
            done.add(a)
            for b in done:
                m = tuple(map(max, a, b))
                for term in (m, tuple(x if gate else 0 for x, gate in zip(m, a)),
                             tuple(x if gate else 0 for x, gate in zip(m, b))):
                    if term not in done:
                        pool.add(term)
        old = done
        print("depth", depth, "tables", len(old))
    return sorted(old)


def signatures(rows, points):
    indexes = [GRID.index(p) for p in points]
    return [tuple(row[j] for j in indexes) for row in rows]


def singled_out(rows, points):
    keys = signatures(rows, points)
    counts = Counter(keys)
    return {i for i, key in enumerate(keys) if counts[key] == 1}


def witness(center, change):
    """Two centers, five variants on the axes per center, 3+2 inside."""
    def imax(a, b):
        return max(a, b) if b else 0

    def value(x, y):
        # The last gate must be the axis variable we retain.
        first, last = (y, x) if change == 'remove_y' else (x, y)
        outer = max(0 if change == 'origin' else 1,
                    0 if change == 'remove_x' else x,
                    0 if change == 'remove_y' else y,
                    imax(2, x) if change == 'boost_x' else 0,
                    imax(2, y) if change == 'boost_y' else 0)
        if center == 'A':
            z = {'drop2': 0, 'raise_x': max(2, x + 1),
                 'raise_y': max(2, y + 1)}.get(change, 2)
        else:
            z = max(x + (1 if change == 'lower_x' else 2),
                    y + (1 if change == 'lower_y' else 2))
        return max(outer, imax(imax(z, first), last))

    return tuple(value(x, y) for x, y in GRID)


def family():
    common = ['center', 'origin', 'remove_x', 'remove_y', 'boost_x', 'boost_y']
    return [witness(c, v) for c, extra in [('A', ['drop2', 'raise_x', 'raise_y']),
                                          ('B', ['lower_x', 'lower_y'])]
            for v in common + extra]


def can_identify(rows, budget, queries=GRID):
    """Simple minimax on actual numeric answers, without a greedy restriction."""
    cols = [tuple(row[GRID.index(p)] for row in rows) for p in queries]

    @lru_cache(None)
    def win(remaining, k):
        if len(remaining) <= 1:
            return True
        if k == 0:
            return False
        for col in cols:
            buckets = {}
            for i in remaining:
                buckets.setdefault(col[i], []).append(i)
            if len(buckets) > 1 and all(win(tuple(ids), k - 1)
                                        for ids in sorted(buckets.values(), key=len, reverse=True)):
                return True
        return False

    return win(tuple(range(len(rows))), budget)


def main():
    rows = tables()
    check(len(rows) == 373, 'function count')
    check(len(singled_out(rows, FIXED)) == len(rows), 'eight fixed queries')
    covered = set()
    for pair in combinations(INSIDE, 2):
        covered.update(singled_out(rows, BORDER + pair))
    check(len(covered) == len(rows), 'seven target-dependent examples')
    print("Individually identifiable with at most seven examples:", len(covered))
    hard = family()
    check(len(set(hard)) == 17 and set(hard) <= set(rows), 'witness membership')
    b = witness('B', 'center')
    alternatives = hard[10:]
    regions = [{p for x, y, p in zip(b, alt, GRID) if x != y} for alt in alternatives]
    check(len(regions) == 7 and all(regions) and
          all(s.isdisjoint(t) for s, t in combinations(regions, 2)), 'B lower bound')
    print("B has seven nonempty disjoint disagreement regions.")
    check(not can_identify(hard, 7), 'adaptive lower bound on 17 witnesses')
    check(can_identify(hard, 8, FIXED), 'positive control')
    check(can_identify(hard[:-1], 7), 'remove one witness control')
    print("17 witnesses: 7 adaptive queries fail, 8 suffice. Removing the last witness allows 7.")
    print("5x5 grid, depth <= 2: target-specific worst case 7, adaptive worst case 8.")


if __name__ == '__main__':
    main()
