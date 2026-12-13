"""Finite cross-check for the two-variable example. Python 3.10+, no packages."""

from itertools import combinations, product
from pathlib import Path
from runpy import run_path


GRID = tuple(product(range(5), repeat=2))


def close(seeds):
    """Least set of evaluation vectors closed under max and both orders of imax."""
    known = set(seeds)
    queue = list(known)
    i = 0
    while i < len(queue):
        a = queue[i]
        for j in range(i + 1):
            b = queue[j]
            join = tuple(map(max, a, b))
            imax_ab = tuple(x if y else 0 for x, y in zip(join, b))
            imax_ba = tuple(x if y else 0 for x, y in zip(join, a))
            for vec in (join, imax_ab, imax_ba):
                if vec not in known:
                    known.add(vec)
                    queue.append(vec)
        i += 1
    return known


def smallest_differences(vectors):
    # A test set separates all different vectors iff it hits every difference.
    diffs = {frozenset(p for p, x, y in zip(GRID, v, w) if x != y)
             for v, w in combinations(vectors, 2)}
    minimal = []
    for points in sorted(diffs, key=len):
        if not any(prev <= points for prev in minimal):
            minimal.append(points)
    return set(minimal)


def predicted_regions(d):
    regions = set()
    for i in (0, 1):
        for other_present in (False, True):
            region = frozenset(p for p in GRID if p[i] > d + p[1-i]
                               and bool(p[1-i]) == other_present)
            regions.add(region)
    if d == 1:
        regions.add(frozenset({(0, 0)}))
    if d >= 2:
        regions.update(frozenset({p}) for p in product(range(2), repeat=2))
    return regions


def count_suites(regions, vectors):
    """Check all unordered eight-point subsets against the actual differences."""
    # Every nonempty difference contains a minimal one. This test is exact.
    masks = tuple(sum(1 << GRID.index(p) for p in r) for r in sorted(regions, key=len))
    answers = []
    total = 0
    for indices in combinations(range(len(GRID)), 8):
        total += 1
        mask = sum(1 << i for i in indices)
        if all(mask & r for r in masks):
            projected = {tuple(v[i] for i in indices) for v in vectors}
            if len(projected) != len(vectors):
                raise ValueError("two tables agree on a proposed suite")
            answers.append(tuple(GRID[i] for i in indices))
    if (total, len(answers)) != (1081575, 4):
        raise ValueError("unexpected number of eight-point suites")
    print(f"Eight-point subsets={total}  complete={len(answers)}")
    for suite in answers:
        print(" ", *suite)


def main():
    seeds = {(0,) * len(GRID), *zip(*GRID)}
    for d in range(3):
        vectors = close(seeds)
        regions = smallest_differences(vectors)
        if regions != predicted_regions(d) or not all(regions):
            raise ValueError(f"unexpected minimal differences at D={d}")
        if any(a & b for a, b in combinations(regions, 2)):
            raise ValueError("the minimal differences overlap")
        print(f"D={d}  distinct vectors={len(vectors)}  minimum tests={len(regions)}")
        if d == 2:
            count_suites(regions, vectors)
            demo = run_path(str(Path(__file__).with_name("challenge.py")))
            demo["check_examples"](regions)
            print("Example pairs checked against the eight minimal differences.")
        seeds = vectors | {tuple(x + 1 for x in v) for v in vectors}


if __name__ == "__main__":
    main()
