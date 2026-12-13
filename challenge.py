"""Find a pair of expressions missed by a proposed test suite (n = D = 2)."""
import argparse
from itertools import product


def val(expr, p):
    if isinstance(expr, int):
        return expr
    if isinstance(expr, str):
        return p[0 if expr == "x" else 1]
    op, a, b = expr
    a, b = val(a, p), val(b, p)
    if op == "+":
        return a + b  # used only for the two successive applications of successor
    return 0 if op == "imax" and b == 0 else max(a, b)


def render(expr):
    if isinstance(expr, tuple):
        op, a, b = expr
        if op == "+":
            return f"({render(a)} + {render(b)})"
        return f"{op}({render(a)}, {render(b)})"
    return str(expr)


def pairs():
    """Each triple gives an input, a lower expression, and a candidate to raise it."""
    for x, y in product(range(2), repeat=2):
        inside, floor = 2, ("max", 1, ("max", "x", "y"))
        for var, active in zip(("x", "y"), (x, y)):
            if active:
                inside = ("imax", inside, var)
            else:
                floor = ("max", floor, ("imax", 2, var))
        if x and y:
            floor = ("max", "x", "y")
        yield (x, y), floor, inside
    for a, b, point, both in (("x", "y", (4, 0), (4, 1)),
                               ("y", "x", (0, 4), (1, 4))):
        floor = ("+", b, 2)
        yield point, ("max", floor, ("imax", a, b)), a
        yield both, floor, ("imax", a, b)


def missed(points):
    for point, f, extra in pairs():
        if all(val(extra, p) <= val(f, p) for p in points):
            return point, f, ("max", f, extra)
    return None


def check_examples(suites):
    """Match the eight examples to the minimal grid differences found by check.py."""
    grid = tuple(product(range(5), repeat=2))
    actual = {frozenset(p for p in grid if val(e, p) > val(f, p))
              for _, f, e in pairs()}
    if actual != suites or len(actual) != 8:
        raise ValueError("the example pairs miss a minimal difference set")
    full = [p for p, _, _ in pairs()]
    if missed(full) is not None:
        raise ValueError("the eight representatives should be complete")
    for p in full:
        rest = [q for q in full if q != p]
        w, f, g = missed(rest)
        if w != p or val(f, w) == val(g, w) or any(val(f, q) != val(g, q) for q in rest):
            raise ValueError("invalid separating pair")


def point(s):
    try:
        x, y = map(int, s.split(","))
        if min(x, y) >= 0:
            return x, y
    except ValueError:
        pass
    raise argparse.ArgumentTypeError("use nonnegative integers separated by a comma, e.g. 4,1")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("points", type=point, nargs="*", metavar="x,y",
                        help="space-separated points, e.g. 0,1 1,0")
    points = set(parser.parse_args().points)
    match = missed(points)
    if match is None:
        print("Complete for n = D = 2 by LevelTests.characterization.")
        return
    p, f, g = match
    print(f"These agree on all {len(points)} distinct inputs supplied.")
    print("f =", render(f))
    print("g =", render(g))
    print(f"At {p}, f = {val(f, p)} and g = {val(g, p)}.")


if __name__ == "__main__":
    main()
