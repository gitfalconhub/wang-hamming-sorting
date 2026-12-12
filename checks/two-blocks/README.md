# Sorting gaps for two separated blocks

Fix an even cutoff $K=2(r+1)$. Write $V(x,h)$ for the number of labeled binary words of length $|x|$ at Hamming distance at most $h$ from $x$ and with at most $K$ changes between adjacent positions along the **linear** word. A negative radius contributes zero. Only the center's weight is preserved when sorting. The words counted can have any weight.

For an interior word $u$ and a tail length $s$, define

$$
D_s(u,h)=V(1u10^{s+2},h)-V(u10^{s+1},h-1)
             -V(1u0^{s+1},h-1)+V(u0^s,h-2).
$$

The second boundary condition uses

$$
D_-(v,h)=V(1v010,h)-V(v01,h-1)-V(1v0,h-1)+V(v,h-2).
$$

All parameters in the next two statements are natural numbers. Empty blocks are allowed.

* For $u=1^i0^a1^j0^b1^k$ and $2h\le |u|+s+2$,
  $$D_s(u,h)\le D_{a+b+s}(1^{i+j+k},h).$$
* For $v=1^i0^a1^j0^b$ and $2h\le |v|+2$,
  $$D_-(v,h)\le D_{a+b}(1^{i+j},h).$$

Each right side sorts the center in each of the four terms on the left. For example, let $G(x,h)=V(\mathrm{sort}(x),h)-V(x,h)$, with ones first. The first inequality says

$$
G(1u10^{s+2},h)+G(u0^s,h-2)
\ \ge\ G(u10^{s+1},h-1)+G(1u0^{s+1},h-1).
$$

The [six-run result](../../WangSorting/SixRunFormalTheorem.lean) addresses individual sorting gaps. Knowing four separate gaps are nonnegative does not imply this comparison of their sums. These two inequalities apply to every positive even cutoff, including six. They leave the general fixed-weight conjecture for arbitrary centers and cutoffs open.

## Verification

[WordDifference.lean](WordDifference.lean) proves `WangSorting.WordDifference.two_blocks` and `WangSorting.WordDifference.two_blocks_return`. [CheckTwoBlocks.lean](CheckTwoBlocks.lean) applies both theorems directly to finite sets defined by coordinate conditions, including the convention at negative radii.

The proof uses the toolchain and Mathlib revision of [this base commit](https://github.com/gitfalconhub/wang-hamming-sorting/commit/977e0a5ed6fa65cdfb558039bcd6921da04809e2). From the repository root, with the pinned dependencies and their compiled files available, run

```sh
python3 checks/two-blocks/check.py --sources-only
lake env python3 checks/two-blocks/check.py
```

The [driver](check.py) verifies the [source hashes](sources.sha256), compiles 20 repository dependencies and 12 local modules in a fresh directory with warnings treated as errors, replays the 12 modules with Lean's kernel checker, and checks the axiom reports of 89 public theorems. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Paths with a directory in the manifest are relative to the repository root. Other paths are relative to this directory. This standalone check is separate from the default Lake build.

## Proof outline

1. [OrdinaryBox](OrdinaryBox.lean) converts ordinary counts to sums over two variables recording mismatches and changes. [MixedTrace](MixedTrace.lean) collects the four signed terms into a single matrix trace for each boundary condition.
2. [BlockPolynomials](BlockPolynomials.lean) gives two ring identities for the difference between the grouped and original traces, initially replacing each power of a letter matrix $T$ by $I+[m](T-I)$, where $[m]=1+z+\cdots+z^{m-1}$ and $[0]=0$. The identities factor out $(1-z)^2(1-t^2)$ for mismatch variable $z$ and change variable $t$.
3. [IntervalCone](IntervalCone.lean), [RegularSign](RegularSign.lean) and [BalancedSign](BalancedSign.lean) verify that the remaining coefficients are sums of symmetric unimodal polynomials with the required center. [RunLift](RunLift.lean) and [BlockLift](BlockLift.lean) restore the original powers while keeping the two traces paired.
4. [BoxSign](BoxSign.lean) and [SeparatedBlocks](SeparatedBlocks.lean) telescope the cutoff and radius sums. The remaining first difference has the desired sign up to the specified radius. [WordDifference](WordDifference.lean) returns to the original cardinalities.

## Context and attribution

This work was developed with Codex assistance in the gitfalconhub project, which also acknowledges earlier Gemini assistance. It concerns [Hailin Wang’s Remark 4](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint). [Kyle Marieb’s proof](https://github.com/lefttosolve2/open-math-agents/pull/260296) treats the original comparison with a constant center. [Rainbows4Blood](https://github.com/lefttosolve2/open-math-agents/pull/165898) discusses the four-run case. We make no priority claim. The project uses @sarrazola’s Left to Solve definitions for mo-491521 in WangEight.Original. See the [upstream notice](../../third_party/left-to-solve/NOTICE).
