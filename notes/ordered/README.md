# Copying an isolated bit at radius $p+E-1$

For a binary center $y$, let $V(y,d)$ count the binary words of the same length that differ from $y$ in at most $d$ positions and have at most four changes between consecutive bits. Group the ones of $y$ at the beginning to obtain $y^*$. The grouping gap is

$$
G(y,d)=V(y^*,d)-V(y,d).
$$

[Hailin Wang’s Remark 4](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint) asks whether this gap is nonnegative at every proper radius. We prove a growth inequality at one radius determined by the runs of the center.

## Theorem

Let a binary core $B$ begin and end in one and have $p\ge3$ runs of ones. Set

$$
E=|B|-(2p-1),\qquad d=p+E-1 .
$$

Choose any run of length one in $B$ and duplicate its bit to obtain $B'$. The mark may have either color and may be at a core endpoint. For every integer $M\ge\max(1,E)$,

$$
G(B'0^M,d)-G(B0^M,d)\ge3.
$$

The radius stays fixed during duplication. The grouped center is formed separately at each length, using that center's own weight. The restriction on $M$ is exactly positive padding and $2d<|B|+M$. There is no limit on the number or sizes of the other runs.

The bound is sharp. Take $B=10101$, duplicate the first bit and set $M=1$, so $d=2$. Count the words excluded from each ordinary radius-two ball by the change cutoff. At length six both the old center 101010 and its grouped center 111000 lose only 101010. At length seven one can list the excluded words by choosing five or six of the six possible cuts and either initial bit.

| Center | Excluded words within distance two |
|---|---|
| 1101010 | 0101010, 0101011, 1001010, 1011010, 1101010 |
| 1111000 | 1011010, 1101010 |

All unrestricted balls of the same length and radius have equal size. Thus the old gap is zero and the new gap is three.

## Proof by the colors of the longer runs

Call a run of length at least two a longer run. Read the colors of the longer runs of **the doubled core**, one letter per run. If there are at most five letters, the original core has at most four longer runs, so the [earlier computer-assisted theorem](../marked-runs.md) gives the required margin.

Otherwise put $N=E+1\ge6$. Merge adjacent equal letters of the list into blocks. Equivalently, keep one representative site in each core run and call the other sites extras. The word of extras has length $N$ and the same order of color blocks as the list. We keep the original marked site as representative, so the inserted site is an extra. Reversal of the core preserves the count, since reversal of the full word followed by a rotation restores the exterior zeros to the end. At an even change cutoff the linear and circular admissibility tests coincide.

Use the [exact counting formula and refunds](ledger.md) and the [padding argument](padding.md). Write $m=M-E$. The latter argument reduces the proof to $0\le m\le3$ with $M\ge1$, preserving each stated margin. The following seven cases exhaust the list.

| Color blocks | Lower bound on the gain | Proof |
|---|---|---|
| Five or more | $5N-17$ | [Counting intervals through the mark](many-long-runs.md) |
| Four | $5N-12$ | [Three cut positions](four-block-runs.md) |
| 010 | $N+47$ | [Distances between the occupied runs](three-block-010.md) |
| 101 | $20$ | [Refunds and triples](ordered-middle.md) |
| 01 or 10 | $49$ | [Two blocks and coincident cuts](two-blocks.md) |
| 0 | $73$ | [Longer zero-runs only](ordered-zeros.md) |
| 1 | $68$ | [Longer one-runs only](ordered-ones.md) |

The first three cases contain 010 as a subsequence. This prevents a single internal interval of ones from simultaneously covering every extra zero and excluding every extra one. The last four cases have order $1^*0^*1^*$. Here an interval can reach a higher score, so those proofs keep additional terms from the exact count. Every displayed lower bound is at least three.

## Verification scope

This is a written and computer-assisted proof. It leaves the fixed-weight inequality at arbitrary radii open in this development.

* [ExtraBlockLedger.signed_gap](../../WangSorting/Ordered/ExtraBlockLedger.lean) and [ExtraBlockGain.gain_lower](../../WangSorting/Ordered/ExtraBlockGain.lean) are Lean results for ordinary word counts. The first computes the gap with a weight bound, and the second gives a lower bound on the gain with the doubled weight at most $d$. See [the precise hypotheses](ledger.md#formal-scope).
* Lean checks the arithmetic for the [010-containing cases](../../WangSorting/Ordered/ExtraBlockBudget.lean), [101](../../WangSorting/Ordered/OrderedMiddleBudget.lean), [zero-runs](../../WangSorting/Ordered/OrderedZerosBudget.lean) and [remaining cases](../../WangSorting/Ordered/OrderedEdgeBudget.lean) under explicit counting estimates. The interval and triple counts, cut constructions, grouped costs above weight $d$ and proof of the slope sign are written arguments.
* The [earlier certificate](../marked-runs.md) supplies the cases with at most four longer old runs. Its degree bound and integer computations remain necessary. Lean proves the [padding reduction](../../WangSorting/MarkedRuns.lean) given the initial values and slope.

## Reproduction

From the repository root with the pinned toolchain and Mathlib available, run

~~~sh
lake build
lake env lean checks/Axioms.lean > axioms.log
python3 checks/check_axioms.py axioms.log
python3 checks/check_upstream.py
~~~

Run the [earlier numerical certificate](../marked-runs.md#reproduction) separately. The following additional [C++17 check](../../checks/ordered_independent.cpp) compares a direct count of linear words against the signed formula on the four cases avoiding 010. It is independent finite evidence. The proof of these cases does not depend on this check.

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror checks/ordered_independent.cpp -o /tmp/ordered_independent
/tmp/ordered_independent 15 24000
~~~

The direct count tracks the last bit, number of changes and accumulated distance. The second calculation inserts cuts in order, flipping the remaining suffix and tracking its signed imbalance. Both counts must agree on each gap before and after duplication. Assertions must be enabled.

For the exhaustive part fix $d\le15$. The doubled list must have at least six letters and avoid 010. If its first and last longer zero-runs have indices $f,g$ numbered by the preceding one-run, there are at most $f+(g-f+1)+(p-g)=p+1$ letters. Without a longer zero-run there are at most $p$. Thus $5\le p\le d-4$ and $d\ge9$. The check distributes $N=d+2-p$ extras over the $2p-1$ runs in every admissible way, marking each length-two run in turn and shortening it to recover the old core. For each mark it tests $m=0,\ldots,4$.

The exhaustive part covers 440,712 doubled profiles admitting a mark and 1,945,192 marks. The least gain is 396. One attaining example has $B=10110110110011$, the first bit marked, $d=9$ and $m=0$. The program also runs seeded samples and a test with one elongated run. These latter samples may repeat profiles.

## Attribution

This work is part of gitfalconhub’s Wang sorting project with research and formalization assistance from OpenAI Codex. The [upstream definitions](../../WangEight/Original.lean) are credited to @sarrazola at [Left to Solve revision ffb72ab](https://github.com/lefttosolve2/open-math-agents/blob/ffb72abdd731d6916cafe00b496f141cddb50081/statements/mo-491521.lean). Their [notice](../../third_party/left-to-solve/NOTICE) and [license](../../third_party/left-to-solve/LICENSE) apply to those definitions.

[Kyle Marieb’s theorem](https://github.com/mariebks/open-math-agents/blob/d1fde06c16c7f7d4d2943f6031992791b314a8cf/proofs/mo-491521.lean#L749-L761) proves Wang’s comparison with a constant center. The fixed-weight growth proof here uses the [ordinary-count identity](../second-boundary.md) independently. Related work includes [Rainbows4Blood’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/159606) and [SML1988’s fixed-weight argument at $k=n-4$](https://github.com/SML1988/open-math-agents/blob/7e49e3450d55c31a194ebbcc9414a1b66bcb1e1d/ai-notes/HammingBallCutoff.md).
