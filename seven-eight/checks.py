"""Cross-check the proof's exact seven-point selector and one deliberate error."""
from pathlib import Path
from runpy import run_path

model = run_path(str(Path(__file__).with_name('verify.py')))
grid, check = model['GRID'], model['check']
axis = ((0,0), (1,0), (0,1), (4,0), (0,4))


def select(row):
    def f(x,y):
        return row[grid.index((x,y))]
    if f(4,1) == f(1,4) == 4 and max(f(1,0), f(0,1)) < 2:
        if f(1,1) == 2:
            return axis + ((1,1), (2,2))
        return axis + ((1,1), (1,4) if f(4,0) >= 4 else (4,1))
    return axis + ((4,1), (1,4))


if __name__ == '__main__':
    rows = model['tables']()
    choices = {select(r) for r in rows}
    answers = {q: model['singled_out'](rows,q) for q in choices}
    check(len(rows) == 373 and len(choices) == 4, 'selector branches')
    check(all(i in answers[select(r)] for i,r in enumerate(rows)), 'Lean selector')
    print("All 373 targets uniquely determined by the rule in Teaching.lean.")
    a = model['witness']('A', 'center')
    alt = model['witness']('A', 'raise_y')
    good = select(a)
    bad = good[:-1] + ((2,1),)
    sig = model['signatures']
    check(sig([a], good) != sig([alt], good), 'separation before mutation')
    check(sig([a], bad) == sig([alt], bad), 'expected collision after mutation')
    print("Change (2,2) to (2,1): A and A+y agree on the modified seven.")
    # Count alternatives against the same target, including the output vector.
    good_outputs = sig(rows, good)
    bad_outputs = sig(rows, bad)
    actual = sig([a], good)[0]
    check(actual == sig([a], bad)[0] == (1,1,1,4,4,2,2), 'output vector')
    check((good_outputs.count(actual), bad_outputs.count(actual)) == (1,2), 'candidate counts')
    print("Both transcripts give 1 1 1 4 4 2 2. Compatible functions: 1 -> 2.")
