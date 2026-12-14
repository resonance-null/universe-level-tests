# Seven examples to teach, eight queries to identify

[Українською](README.uk.md) · [Research note, 5 pages](seven-eight.pdf) · [Lean theorems](Adaptive.lean) · [Verification log](verification.txt)

Here are two records from the same hidden function. The final input moves down one unit. Every answer stays the same.

| Run | Six shared inputs in order | Last input | Answers in order | Compatible functions |
|---|---|---|---|---:|
| Q | (0,0) (1,0) (0,1) (4,0) (0,4) (1,1) | (2,2) | 1 1 1 4 4 2 2 | 1 |
| P | (0,0) (1,0) (0,1) (4,0) (0,4) (1,1) | (2,1) | 1 1 1 4 4 2 2 | 2 |

The class here contains 373 functions. Run `python3 -I -S -B checks.py` to check the example. For a harder challenge pick seven points. The program keeps a hardest consistent branch among 17 functions and shows two that still fit.

```sh
python3 -I -S -B play.py 0,0 1,0 0,1 3,0 0,3 4,1 1,4
```

Append `1,1` to that command. Or replace the points with your own on the grid from 0 to 4. You can run any prefix and use each answer to choose the next query. Ties are deterministic. The game uses a subset of the full class and a different axis pair from the opening example.

## What the proof says

A target is a function on pairs of natural numbers, including zero. Expressions use 0, x, y, successor (+1), max, and imax(a,b), which is zero for b = 0 and max(a,b) otherwise. At most D successors may occur along any root-to-leaf path. Expressions can be arbitrarily large. Equivalent expressions count once.

| Successor bound | Target-specific teaching | Adaptive identification | Same tests for every target |
|---|---:|---:|---:|
| D = 2 | 7 | 8 | 8 |
| Any D ≥ 3 | 8 | 8 | 8 |

Each entry is the exact worst-case minimum. The teacher knows the function and chooses examples that exclude every other function by consistency alone. A deterministic learner knows the class, picks each next input from earlier answers and sees the full natural-number result. A successful transcript determines one function. A strategy with a uniform finite query bound can be truncated at that bound, so the tree model covers it. The fixed-set column also follows from the [previous result](https://github.com/resonance-null/universe-level-tests/tree/9ac36f4139d90e024465150bea9afd70d36ccdc9).

![Two possible targets agree on both axes. With just two interior probes, one needs two diagonal points and the other needs one point on each side.](overview.png)

Before a learner visits the positive quadrant the two targets give identical answers. Its first interior query cannot meet both requirements. The [note](seven-eight.pdf) gives the full construction, the teacher's selection rule and the third target that closes the gap.

## Reproduce the results

Use Python 3.10+ without third-party packages. The direct computation closes the finite grid under the operations. On the grid, a particular 17-function subfamily needs eight queries, and each single deletion needs exactly seven. This establishes inclusion minimality of that family on the grid. A smaller family elsewhere may exist.

```sh
python3 -I -S -B verify.py
python3 -I -S -B checks.py
python3 -I -S -B play.py --check
```

For the unrestricted natural domain use Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9). Put its bin directory on PATH or set LEAN_BIN. Run from this directory. The script builds in a temporary directory, treats warnings as errors and checks the reported axioms. No network or Mathlib required once the tools are installed.

```sh
sha256sum -c SHA256SUMS
bash verify.sh
bash verify.sh --all   # optional proof export and replay, needs the full Linux tool bundle
```

| File | Result to inspect |
|---|---|
| [UniverseSparseWitness.lean](UniverseSparseWitness.lean) | Unmodified source from [v1.0.0](https://github.com/resonance-null/universe-level-tests/blob/9ac36f4139d90e024465150bea9afd70d36ccdc9/UniverseSparseWitness.lean). Numerical semantics and sparse equivalence. |
| [Teaching.lean](Teaching.lean) | The eight fixed points and the seven-point rule for every depth-two target. |
| [Witnesses.lean](Witnesses.lean) | Explicit competitors and their required regions. |
| [Adaptive.lean](Adaptive.lean) | Decision trees, indistinguishable histories, gap and no_gap for every budget k. |
| [verify.py](verify.py), [checks.py](checks.py), [play.py](play.py) | Finite closure, teacher and mutation checks, two search procedures on shared tables. |

The default Lean check prints the axiom lists. The extended run exports both theorems together, then uses leanchecker, leanchecker-paranoid, nanoda_bin, lean4lean, con-leche and con-ron. They share components and count declarations differently. [Recorded local run](verification.txt). The finite counts and deletion experiment are Python results. The Lean proofs of the exact bounds do not depend on them.

## Context and scope

The teacher model adapts [Goldman and Kearns](https://doi.org/10.1006/jcss.1995.1003) to numerical answers. See [Angluin](https://doi.org/10.1016/j.tcs.2003.11.004) on query learning and [Géran](https://doi.org/10.4230/LIPIcs.CSL.2026.39) on the universe-level algebra. We welcome references for these exact bounds. We make no priority or peer-review claim.

The results concern this expression language and this information model. They do not measure neural models, randomized error-tolerant strategies, syntax-directed algorithms or the soundness of the Lean kernel.

Resonance Null · Artur Onysko. OpenAI Codex developed the mathematical argument, formalization, experiments and writing. Code under the [MIT license](LICENSE). Research text and diagrams under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Resonance Null brand mark is excluded.
