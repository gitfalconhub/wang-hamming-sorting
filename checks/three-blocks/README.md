# Signed comparisons with three separated zero blocks

Use the [two-block definitions](../two-blocks/README.md). Fix any positive even cutoff $K=2(r+1)$. The count $V(x,h)$ is over **all** binary words at Hamming distance at most $h$ from $x$ and with at most $K$ changes along the linear path. A negative radius contributes zero. Define

$$
D_s(u,h)=V(1u10^{s+2},h)-V(u10^{s+1},h-1)
            -V(1u0^{s+1},h-1)+V(u0^s,h-2),
$$

$$
D_-(v,h)=V(1v010,h)-V(v01,h-1)-V(1v0,h-1)+V(v,h-2).
$$

These expressions compare four related centers. Grouping the ones in each center gives the right side in the statements below. All lengths, $r$, and $h$ are natural numbers. In particular, a block can be empty.

* **Return boundary.** Let $v=1^i0^a1^j0^b1^k0^c$. For $2h\le |v|+2$,
  $$D_-(v,h)\le D_{a+b+c}(1^{i+j+k},h).$$
  [ReturnWords](ReturnWords.lean) proves `WangSorting.ThreeReturn.three_blocks_return`. [ReturnReview](ReturnReview.lean) checks the coordinate counts.
* **Ordinary boundary with an arbitrary tail.** Let $u=0^a1^j0^b1^k0^c$. For $2h\le |u|+s+2$,
  $$D_s(u,h)\le D_{a+b+c+s}(1^{j+k},h).$$
  [TailWords](TailWords.lean) proves `WangSorting.FreeTail.three_blocks_tail`. [TailReview](TailReview.lean) checks the coordinate counts.

The ordinary assertion allows all $s$, including zero. It imposes zero exterior one pads in the interior word $u$. The comparison with arbitrary one pads on both ends of $u$ is outside these statements. The results address signed differences in [Hailin Wang’s fixed-weight question, Remark 4](https://mathoverflow.net/q/491521). They leave the conjecture for arbitrary centers and cutoffs open.

## Proof

Write $[m]=1+z+\cdots+z^{m-1}$ and $[0]=0$. The central issue is that several pairs of nonempty runs may trigger the same contribution. [Crossing](Crossing.lean) uses
$$
E_c(a,j,b,k)=[c][a+b][j+k]+[b][j]([a+k]-[c]).
$$
For $c>0$ its constant coefficient is one when at least one of $aj,ak,bk$ is positive and zero otherwise. Each overlap is counted once. When $c\ge a$, an equivalent expression is $[a][c+b][j+k]+z^a[b][k][c-a+j]$. When $c<a$, the difference $[a+k]-[c]$ is already a shifted interval.

The [variable-tail correction](TailKernel.lean) is
$$
H_d=[d]E_c(a,j,b,k)+[b][j][k]([a+c]-[d]).
$$
For $d\le a+c$ the second summand is nonnegative in the interval basis. For $d>a+c$ rewrite the expression as
$$
[a][c][j+k][d+b]+z^c[a][b][j][d+k-c]+z^a[b][k][c][d+j-a].
$$
All products are centered at $(a+j+b+k+c+d-4)/2$ when nonzero. [PathKernel](PathKernel.lean) supplies the $d=1$ case.

[ThreeReturn](ThreeReturn.lean) and [FreeTail](FreeTail.lean) check the complete trace identities in a commutative ring. [ThreeGrades](ThreeGrades.lean) supplies the high-degree calculations. A linear program helped find decompositions. The Lean proofs verify the resulting expressions exactly and require no solver. The [run lifting argument](../two-blocks/RunLift.lean) promotes the length variables together in the original and grouped traces. The centered polynomial comparison then gives the claimed inequalities on cumulative word counts.

## Checking

This directory depends on the 11 proof modules under [checks/two-blocks](../two-blocks) and the repository dependencies listed in [sources.sha256](sources.sha256). Paths containing a directory are relative to the repository root. Other paths are relative to this directory. From the repository root with the pinned dependencies compiled, use

```sh
python3 checks/three-blocks/check.py --sources-only
lake env python3 checks/three-blocks/check.py
```

The [driver](check.py) verifies the manifest, compiles 41 sources in a temporary directory with warnings treated as errors, replays the 21 local proof modules with Lean’s kernel checker and audits the named theorems. It prints the two original and two coordinate statements. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. This check is independent of the default Lake build.

## Attribution

The work was developed with Codex assistance in the gitfalconhub project, which also acknowledges earlier Gemini help. The ordinary counts use @sarrazola’s Left to Solve definitions for mo-491521 via WangEight.Original. See the [upstream notice](../../third_party/left-to-solve/NOTICE). [Kyle Marieb](https://github.com/lefttosolve2/open-math-agents/pull/260296) proved the original comparison against a constant center. The repository’s [six-run theorem](../../WangSorting/SixRunFormalTheorem.lean) treats ordinary fixed-weight sorting for six runs. No priority claim is made.
