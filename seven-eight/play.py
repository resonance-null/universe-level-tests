"""Try to identify one of 17 tables. The oracle keeps a hardest consistent branch."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys

model = run_path(str(Path(__file__).with_name("verify.py")))
GRID = model["GRID"]
ROWS = model["family"]()
NAMES = ("A", "A00", "Ax", "Ay", "A10", "A01", "A11", "A+x", "A+y",
         "B", "B00", "Bx", "By", "B10", "B01", "B-x", "B-y")
ALL = tuple(range(len(ROWS)))


def parts(ids, j):
    groups = {}
    for i in ids:
        groups.setdefault(ROWS[i][j], []).append(i)
    return {answer: tuple(branch) for answer, branch in groups.items()}


@lru_cache(None)
def cost(ids):
    """Minimum further worst-case queries. Split all distinct nonconstant columns."""
    if len(ids) <= 1:
        return 0
    splits = {tuple(sorted(groups.values())) for j in range(len(GRID))
              if len(groups := parts(ids, j)) > 1}
    return 1 + min(max(cost(t) for t in split) for split in splits)


def reply(ids, point):
    groups = parts(ids, GRID.index(point))
    return max(groups.items(), key=lambda e: (cost(e[1]), len(e[1]), -e[0]))


def challenge(queries):
    ids = ALL
    print("17 possible functions. Can you force a unique answer in seven queries?")
    for k, point in enumerate(queries, 1):
        answer, ids = reply(ids, point)
        print(f"{k:2}  {point} -> {answer}    {len(ids)} left")
        if len(ids) == 1:
            print("Identified", NAMES[ids[0]])
            return
    a, b = ids[:2]
    j = next(j for j in range(len(GRID)) if ROWS[a][j] != ROWS[b][j])
    print(f"{NAMES[a]} and {NAMES[b]} both fit. At {GRID[j]} they return {ROWS[a][j]} and {ROWS[b][j]}.")
    print(f"Optimal remaining worst-case cost: {cost(ids)}")


def self_test():
    assert cost(ALL) == 8
    costs = [cost(ALL[:i] + ALL[i+1:]) for i in ALL]
    assert all(c == 7 for c in costs), costs
    # Compare every deletion with the separate depth-limited search.
    for i in ALL:
        sub = ROWS[:i] + ROWS[i+1:]
        assert model['can_identify'](sub, 7) and not model['can_identify'](sub, 6)
    # Worst response to every distinct first question must leave at least seven.
    assert min(cost(reply(ALL, p)[1]) for p in GRID) == 7
    for i, j in combinations(ALL, 2):
        assert ROWS[i] != ROWS[j]
    print("Full witness set: 8. All 17 single deletions: exactly 7 on the grid.")
    print("Both searches agree. Every first query checked.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--check"]:
        if not __debug__:
            raise SystemExit("Use Python without optimization for self-tests.")
        self_test()
    else:
        try:
            queries = [tuple(map(int, s.split(','))) for s in sys.argv[1:]]
            if any(p not in GRID for p in queries):
                raise ValueError
        except ValueError:
            raise SystemExit("Use x,y pairs with both coordinates from 0 to 4.")
        challenge(queries or model['BORDER'] + ((1,1),(4,1)))
