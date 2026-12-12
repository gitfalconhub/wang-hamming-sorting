# All run orders at the fixed radius $d=p+E-2$

This concerns [Hailin Wang’s fixed-weight Remark 4](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint). It extends the [preceding radius](../ordered/README.md) by one step.

## Result

Let $V(y,d)$ count binary words at Hamming distance at most $d$ from $y$ with at most four linear changes. Put $G(y,d)=V(1^{|y|_1}0^{|y|_0},d)-V(y,d)$. Let $B$ begin and end in one and have $p\ge3$ one-runs. Put $E=|B|-(2p-1)$ and **$d=p+E-2$**. Duplicate any singleton run in the core to form $B'$. Append the same $M\ge1$ zeros to both, with $2d<|B|+M$. Then the computer-assisted argument below gives
$$
\boxed{G(B'0^M,d)-G(B0^M,d)\ge1.}
$$

There is no upper bound on core length, padding, number of runs or lengths of gaps between the longer runs. The radius is fixed by the old core. In particular one cannot apply this theorem repeatedly at the same radius without justifying the radius condition anew.

## Exhaustive split

Let $s$ count runs of the old core of length at least two. Deleting one representative from each doubled run gives $N=E+1$ extras, in $s+1$ nonunit runs. Merge consecutive extras of the same color to read the order. Put $m=M-(N-3)\ge0$.

| Condition | Lower bound on gain for all admissible padding | Evidence |
|---|---:|---|
| $s\le4$ | 2 | [Polynomial certificate](lower-small-runs.md) |
| $s\ge5$, contains 01010 as a subsequence | $2M+7$ | [Counting proof](lower-radius.md) |
| $s\ge5$, exactly 10101 | $2m+1$ | [Five-block proof](lower-five-block.md) |
| $s\ge5$, 1010 or 0101 | 108 | [Four blocks](four-slots.md) |
| $s\ge5$, 101 or 010 | 87 or 160 respectively | [Three blocks](three-slots.md) |
| $s\ge5$, 10 or 01 | 547 | [One and two blocks](short-full.md) |
| $s\ge5$, 1 or 0 | 600 or 644 respectively | [One and two blocks](short-full.md) |

Every merged list is alternating. Six or more blocks have five consecutive blocks starting with zero. Exactly five start with zero or give 10101. All shorter orders are in the last four rows. This exhausts the hypotheses.

The useful mechanism for further work is to count how many inserted 01 pairs actually carry changes. If neither the entering edge nor the internal edge changes, removing that pair decreases the distance and the radius together. There are at most four active pairs. At three active pairs the near-perfect mismatch case can be expensive. For the shortest orders the solution is to restore the previously discarded four-change contribution. Copy the preceding candidate bit into the new position to preserve every active pair. Then insert a fourth cut in a controlled position to produce three prefixes outside the copying image. [The witness](short-full.md#why-the-previous-shortcut-fails) with reduced gain $-25$ and actual gain $29,835$ explains why this distinction is necessary.

## Proof status

The finite calculations establish signs of coefficients after the degree bounds in the written proof. One certificate works directly on linear words for at most four old nonunit runs. A second certificate expands over selected 01 pairs for the remaining orders of length at most four. In each case the proof explains why those finite calculations imply inequalities for unbounded lengths. The arguments for five or more blocks use direct estimates.

* [The exact signed sum](../../WangSorting/Lower/LowerRadiusLedger.lean) works with ordinary counts. [The five-width implication](../../WangSorting/Lower/LowerRadiusTransfer.lean) proves that the allowable initial widths through four and the difference from four to five suffice. It does not require early monotonicity. For example, at $d=8$, marking bit two of 10100100110011 gives gains 413 and 402 for $M=4,5$.
* [The bridge](../../WangSorting/Lower/LowerRadiusBridge.lean) proves the implication from explicit score caps and numerical counting hypotheses to a lower bound on the ordinary counts. [The interval estimates](../../WangSorting/Lower/LowerRadiusBudget.lean) and [the 10101 arithmetic](../../WangSorting/Lower/LowerFiveBudget.lean) check several inequalities from the written proof. The combinatorial hypotheses still require the geometric arguments.
* [Four blocks](../../WangSorting/Lower/FourSlotProofs.lean), [three blocks](../../WangSorting/Lower/ThreeSlotProofs.lean) and [one or two blocks](../../WangSorting/Lower/ShortSlotProofs.lean) each prove ordinary gain bounds for three specified cores with all admissible padding lengths. They also include arithmetic lemmas useful for the arbitrary cases. The general optional-pair expansion, the four-change construction and the exhaustive integer programs are outside the Lean kernel.

## Reproduction

From the repository root with the pinned Lean toolchain and Mathlib available, run

~~~sh
lake build
lake env lean checks/Axioms.lean > axioms.log
python3 checks/check_axioms.py axioms.log
python3 checks/check_upstream.py
python3 -B checks/lower/run.py
~~~

The last command runs the [serial check](../../checks/lower/ordinary.py) in a temporary directory. Use Python 3.9 or later with assertions enabled, and a C++17 compiler supporting the unsigned 128-bit integer type. The default compiler is clang++. Set CXX to a compiler executable to change it. No downloaded data or saved coefficient grids are needed.

* [Direct certificate](../../checks/lower/lower_marked_runs.cpp) and [shell comparison](../../checks/lower/lower-shell-crosscheck.py) check 90,476,231 scalar coefficients and compare 64,605 validation points.
* [Optional pairs](../../checks/lower/slot_sweep.cpp) check 431,931,870 coefficient vectors. Each vector has five coordinates for the reduced gain and six for the full gain. The program checks shape totals, domain counts, vector counts, coordinate minima and nonnegativity. Modes 1010, 101 and 010 use the reduced gain. Modes 10, 1 and 0 keep the full credit. For three or more active pairs the proof is in the linked notes.
* [Ordinary-word comparison](../../checks/lower/ordinary.py) checks 42,624 predictions by computing linear cutoff-four volumes, including grouped exceptions. It also tests 12,348 high-degree choices at exactly six extras and the early padding regression. Each state stores a distance polynomial in base $2^{28}$, with a bound on all admissible words checked before extracting counts. Only the reduced orders subtract the open-interval count of rank-four prefixes ending in zero. These independent comparisons are consistency tests.

## Attribution

This work is part of gitfalconhub’s Wang sorting project with research and formalization assistance from OpenAI Codex. The [upstream definitions](../../WangEight/Original.lean) are credited to @sarrazola at [Left to Solve revision ffb72ab](https://github.com/lefttosolve2/open-math-agents/blob/ffb72abdd731d6916cafe00b496f141cddb50081/statements/mo-491521.lean). Their [notice](../../third_party/left-to-solve/NOTICE) and [license](../../third_party/left-to-solve/LICENSE) apply to those definitions.

[Kyle Marieb’s theorem](https://github.com/mariebks/open-math-agents/blob/d1fde06c16c7f7d4d2943f6031992791b314a8cf/proofs/mo-491521.lean#L749-L761) proves Wang’s comparison with a constant center. The fixed-weight growth proof here uses the [ordinary-count identity](../second-boundary.md) independently. Related work includes [Rainbows4Blood’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/159606) and [SML1988’s fixed-weight argument at $k=n-4$](https://github.com/SML1988/open-math-agents/blob/7e49e3450d55c31a194ebbcc9414a1b66bcb1e1d/ai-notes/HammingBallCutoff.md).
