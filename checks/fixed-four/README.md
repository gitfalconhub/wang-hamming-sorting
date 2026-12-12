# Wang’s fixed-weight inequality at cutoff four

For a binary center y with w ones, write V(y,d) for the number of binary words within Hamming distance d with at most four **linear** neighboring changes. For every y and every natural d with 2d < n, placing its w ones first and its n−w zeros last gives at least V(y,d). The candidate words may have any weight.

This is the k = 4 case of [Hailin Wang’s Remark 4](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint). The all-cutoff fixed-weight conjecture remains outside the scope of this proof. [Kyle Marieb’s solution](https://github.com/lefttosolve2/open-math-agents/pull/260296) treats Wang’s main, constant-center comparison. [Rainbows4Blood](https://github.com/lefttosolve2/open-math-agents/pull/165898) discusses centers with four circular runs. Our center has no run restriction. We make no priority claim.

## Checking the result

The theorem is `WangSorting.FixedFour.cutoff_four` in [FixedFour.lean](FixedFour.lean). [CheckFixedFour.lean](CheckFixedFour.lean) applies it directly to the cardinality of the sets defined by the coordinate conditions. It also prints the axiom dependencies.

The sources are pinned to gitfalconhub/wang-hamming-sorting at `bb31c8985c4dcdd8e3bb531b55630f7812e9db2e`, with Lean 4.33.1. With that checkout and its Mathlib dependencies prepared, run `lake env python3 checks/fixed-four/check.py` from the repository root. The driver verifies the manifest and compiles into a temporary directory, with a single Lean worker. The optional `--limiter` argument accepts a Python command wrapper. The expected axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## How the proof fits together

1. [TraceWords](TraceWords.lean) expands the original volume by marking one-sites. Grades zero and one cancel between equal-weight centers. [TraceTwoSites](TraceTwoSites.lean), [TraceThreeSites](TraceThreeSites.lean), and [MaskSites](MaskSites.lean) express the other grades using the heights immediately before ones in a signed walk.
2. [Selections](Selections.lean) counts every pair once per third site, including distinct sites of equal height. [GradeValue](GradeValue.lean) cancels the corrections and equates the resulting potential difference with the actual volume difference.
3. [WordRoot](WordRoot.lean) rotates the center to its first lowest before-one height. The first and last bits can then be removed together with a decrease of one in the radius. [HeightValue](HeightValue.lean) identifies the precise change in the potential.
4. [SiteColumns](SiteColumns.lean) compares that change term by term with the grouped increase. The central ingredients are [ColumnExchange](ColumnExchange.lean), [CrossingCount](CrossingCount.lean), [ArcRanks](ArcRanks.lean), [NegativePairs](NegativePairs.lean), [TransitionColumn](TransitionColumn.lean), [ZeroNegative](ZeroNegative.lean), and [DenseColumn](DenseColumn.lean).
5. [WordInduction](WordInduction.lean) supplies induction, complementation, rotation and base cases. [FixedFour](FixedFour.lean) proves the required increment and applies the induction to arbitrary labeled centers.

The work was developed with Codex assistance in the gitfalconhub project. The project also acknowledges earlier Gemini assistance. WangEight.Original uses @sarrazola’s definitions from the Left to Solve formalization of mo-491521. See the repository’s [upstream notice](../../third_party/left-to-solve/NOTICE). No external theorem about the constant comparator is required here.
