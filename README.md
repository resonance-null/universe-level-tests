# Minimum test sets for universe level expressions

**How many inputs do you need to test two formulas for equality everywhere?** For universe level expressions in two variables with at most two nested successors, eight well-chosen inputs suffice. Every seven-input suite misses a pair. This holds over all pairs of natural numbers and for expressions of arbitrary size within the depth bound.

[Four-page research note](paper/main.pdf) · [Lean theorem](Minimum.lean) · [Test a set of points](challenge.py) · [Verification transcript](verification.txt)

### What if you can choose the next test after seeing the answer?

[Seven examples to teach, eight queries to identify](seven-eight/) · [Українською](seven-eight/README.uk.md) · [Play the challenge](seven-eight/play.py)

A teacher who knows the rule can distinguish it with seven examples at successor depth two. A learner choosing queries adaptively still needs eight in the worst case. At every depth bound from three onward both costs are eight. The [follow-up note](seven-eight/seven-eight.pdf) gives the argument and [Lean proofs](seven-eight/Adaptive.lean).

## Try to beat eight

With Python 3.10+ and no packages, pass any seven points to the following program.

```sh
python3 -I -S -B challenge.py 0,0 1,0 0,1 4,0 0,4 4,1 1,4
```

For these seven it gives two expressions that agree at every supplied point.

```text
f = max(x, y)
g = max(max(x, y), imax(imax(2, x), y))
At (1, 1), f = 1 and g = 2.
```

In fact they differ **only at (1,1)**, as proved in [Example.lean](Example.lean). Add that point to the command to obtain a complete suite. The script constructs examples for this two-variable case. The general theorems are in Lean.

<details>
<summary>All four optimal suites inside the 5 × 5 grid</summary>

On the grid with both coordinates between 0 and 4, just **4 of 1,081,575** eight-element subsets work. Each must include the four binary inputs plus (4,1) and (1,4). Pick one of (0,3) and (0,4), and one of (3,0) and (4,0). Larger coordinates give many other optimal suites outside this grid.

![Six required points and two independent choices on the grid](paper/four-sets.png)

</details>

## The result

Fix $n\ge1$ variables and a successor depth bound $D\ge0$. Form expressions from zero, variables, successor, maximum and $\mathrm{imax}(a,b)$, which is zero for $b=0$ and $\max(a,b)$ otherwise. Depth is the maximum number of successors on any path from the root to a leaf. Natural numbers start at zero.

A *complete* test suite works for every pair of such expressions. Agreement on the suite implies agreement everywhere on $\mathbb N^n$. The same suite is chosen before seeing the expressions. Its minimum cardinality is

$$
m(n,D)=n\,2^{n-1}+
\begin{cases}
0 & D=0,\\
1 & D=1,\\
2^n & D\ge2.
\end{cases}
$$

There is also a characterization of **every** complete suite. For each nonempty support $S\subseteq\{1,\ldots,n\}$ and index $i\in S$, include a point whose positive coordinates are exactly those in $S$ and whose coordinate $i$ satisfies

$$
x_i > D + \max_{j\ne i} x_j,
\qquad \max\varnothing=0.
$$

One choice sets $x_i=D+2$ and every other positive coordinate to one. At depth one also include the origin. At depth two or greater include all binary vectors. The necessary regions and extra points are disjoint. For each one, the proof constructs a pair of expressions agreeing everywhere outside it and differing throughout it.

The result concerns the numerical semantics of a standalone expression language. It gives no running-time lower bound for syntax-directed or adaptive algorithms. It establishes no defect or soundness result for the Lean kernel.

## Reproduce

Use Bash, Python 3.10+ and [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0). The Lean modules depend only on Init. The build script checks the Lean commit, builds in a temporary directory, treats warnings as errors and checks the reported axioms of the two main results. It does not install dependencies.

```sh
python3 -I -S -B check.py    # finite experiment alone
bash verify.sh               # finite experiment and Lean proofs
bash verify.sh --all         # also export seven results and replay them
```

If necessary, set the environment variable `LEAN_BIN` to the absolute path of the pinned distribution's bin directory. The full command uses leanexport, leanchecker, leanchecker-paranoid, nanoda_bin, lean4lean, con-leche and con-ron. The [recorded run](verification.txt) used the x86-64 Linux distribution. The six replay configurations share components. The transcript documents a local run without implying external review. The SHA256 line identifies the exported proof data in that run. Use `sha256sum -c SHA256SUMS` on Linux to check the release files.

| File | What to inspect |
| --- | --- |
| [UniverseSparseWitness.lean](UniverseSparseWitness.lean) | Syntax, evaluation, depth, dominant atoms, sparse equivalence and sharpness of the coordinate bound in two variables |
| [Regions.lean](Regions.lean) | Definitions of Complete and Hits, then sufficiency |
| [Separators.lean](Separators.lean) | Exact disagreement sets, necessity and the equivalence theorem `characterization` |
| [Enumeration.lean](Enumeration.lean) | Enumeration without repeated labels and their count |
| [Minimum.lean](Minimum.lean) | Concrete suite, disjointness argument and `exact_minimum` for all natural n and D |
| [Example.lean](Example.lean) | The single exceptional point, its necessity and the exact minimum of eight |
| [check.py](check.py) | Finite closure and enumeration of all eight-point subsets |

The Lean definition uses lists, so repeated points also count toward the lower bound. The two main theorems report exactly `propext`, `Classical.choice` and `Quot.sound`. For a negative control, in a disposable copy reduce the marked coordinate in `sample` in Separators.lean from $D+2$ to $D+1$. The proof of `sample_hits` fails. For $D=2$, the point (3,1) ties the threshold where (4,1) exceeds it.

The Python experiment independently closes the grid tables under the operations for each depth. It finds 6, 52 and 373 distinct tables at depths 0, 1 and 2. At depth two it checks all eight-point subsets against the minimal nonempty disagreement sets and directly checks injectivity on the four survivors. The Python code and counts are separate from the machine-checked general theorem.

## Context and disclosure

The [Lean reference](https://lean-lang.org/doc/reference/latest/The-Type-System/Universes/) describes universe levels. Yoan Géran's [CSL 2026 paper](https://doi.org/10.4230/LIPIcs.CSL.2026.39), especially Definitions 31–32, uses binary and single-large-coordinate valuations to compare canonical sublevels. The question here is the exact minimum and characterization of complete fixed suites. Earlier references for that precise question are welcome.

OpenAI Codex developed the mathematical argument, implemented the formalization and the finite experiment, and drafted the note, illustration and documentation. No priority claim or peer review is implied. Project contact is Artur Onysko, Resonance Null.

The [LaTeX source](paper/main.tex) builds with Tectonic from inside the paper directory using `tectonic -X compile main.tex`. The [MIT license](LICENSE) applies to the Lean files, Python and shell code. The text, illustration and research note are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) with attribution to Resonance Null.
