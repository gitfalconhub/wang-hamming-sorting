# Extension to three alternating blocks of extras

Continuation of [the four-block proof](four-slots.md). Keep all its notation and hypotheses, replacing the order 1010 or 0101 by 101 or 010. In particular $d=p+E-2$, $N=E+1$, $m=M-(N-3)\ge0$, and there are at least six nonunit runs after doubling the singleton. The gain $g$ in the grouped-minus-original gap is bounded below by its value $H$ after removing the four-change credit. The following bounds follow from the written reduction and the attached computation.

| Order | $m=0$ | $m=1$ | $m=2$ | $m\ge3$ |
|---|---:|---:|---:|---:|
| 101 | 87 | 130 | 151 | $168+9(m-3)$ |
| 010 | 160 | 196 | 218 | $235+9(m-3)$ |

Both initial bounds are attained for $H$. The ordinary gains at those examples are larger. This is a computer-assisted proof. The three fixed families below have separate unconditional Lean proofs.

## Changes to the exact count

The two-change candidate can now mismatch all extras. The one-change candidate still cannot. Retain the notation of [the four-block formula](four-slots.md#1-exact-expression-with-the-four-change-term-removed). In the cost $C$ include the additional summand
$$
 (M+4+I(M+3)+J(M+2)+KM)A'_4 .
$$
Add to $H$ the number of new rank-two 11 prefixes at distance $d+3$. The old maxima for these two rows are $d+3,d+2$ respectively, so there is no additional old term. The new 00 contribution at this highest distance can occur only for 101 and the new 11 contribution only for 010. They use the zero-loss entries in the two rank-two orientations. The constant one-candidate scores at most $d+1$ and has zero fee.

Let $Z$ be the number of zero extras in the double. For $Z\ge2$ use the preceding formula for $P$ with $Z$ in place of $L+R$. For $Z=1$ the new weight is $d+2$ and there are $p$ core zeros. Write $f(z)=Mz+\binom z2$. The new fee less the constant refund is
$$
 U=(M+p)(m+2)-M(M+2)+I f(p).
$$
This follows by using the grouped offset-one charge $(M+p)(M+p+4-(d+2))$ and the offset-zero charge when present. If copying a one, subtract $I f(p)$ from $U$ to obtain $P$. If copying the unique zero extra, subtract
$$
 I\left((M+p-1)(m+1)-M(M+2)\right)+J f(p-1).
$$
These are all possibilities. Each expression is affine in $m$ from 3 onward, since $M=N-3+m$ and the quadratic terms cancel. The grouped polynomial has degree at most two in $p$. Its first two forward differences obey the degree limits in the earlier proof.

## Paying the cubic terms

Partition into six monochrome chunks as before. Starting from three color blocks, at most two additional cuts isolate the mark, and the remaining cuts are available. The three equal-color chunk boundaries and the unique $0\to1$ boundary need mandatory pairs. The final zero of order 010 needs one more. The initial $p$ before optional pairs is therefore 5 for 101 and 6 for 010.

For three active pairs the same orientation argument gives coefficient at least $-3$ for perfect mismatch, at least zero if perfect mismatch is impossible and at least 3 if both orientations have at least two agreements. As before these estimates apply to the first four coordinates. The cubic slope is zero. Let $b,c$ be the optional counts at the two interfaces and $t$ the sum of the optional counts in the two exterior gaps. Perfect mismatch requires one active pair at each interface and the third at either end. Thus the entire negative part costs at most $3tbc$.

At least one of the three extra blocks has length at least two. In the following table a variable chosen twice means two distinct optional pairs from that set of positions. The two orientations have agreement counts equal to the length of the indicated block and the sum of the lengths of the other two. Both are at least two.

| Block of length at least two | Two positive terms before multiplying by 3 |
|---|---|
| First | $c\binom t2+c\binom b2$ |
| Last | $b\binom t2+b\binom c2$ |
| Middle | $t\binom b2+t\binom c2$ |

Indeed two changes at one interface do not change the pattern on the blocks. Two exterior changes also leave the pattern unchanged up to complementation, even if one occurs on each side. A single change at the second interface isolates the first block's agreement count, and a single change at the first interface isolates the last. With no effective interior change the middle is isolated. The choices from two exterior gaps combine by the binomial addition identity. **Choose just one row**. Calling its common factor $v$ and the variables inside binomials $u,w$, the deduction is
$$
 -3uvw+3v\left(\binom u2+\binom w2\right)+2v(u+w)
 =\tfrac12v\left(3(u-w)^2+u+w\right)\ge0 .
$$
Reserving two from every quadratic coefficient in the first four coordinates suffices, since the three gap sets are disjoint. This uses exactly the arithmetic in [FourSlotProofs.compensate](../../WangSorting/Lower/FourSlotProofs.lean).

## Finite verification and independent checks

Use the same segment lengths, total degree $3-k$, and binomial coefficients as in [the four-block proof](four-slots.md#4-why-a-finite-computation-suffices-at-degrees-zero-through-two). The new rank-two rows still have at most one factor of $M$. A free zero segment has length at least four, so no domain straddles a grouped exception. At the largest supplementary test input there are at most 50 extras and $p\le8$. Every fixed-rank terminal digit is bounded by $\binom{64}3=41,664<2^{24}$.

[The program](../../checks/lower/slot_sweep.cpp) checks 416,640, 7,841,280 and 68,997,120 vectors per order at degrees zero, one and two respectively. There were no negative entries. The table gives the minima at the segment origins, including the two-unit deductions.

| Order | Degree zero | Degree one | Degree two |
|---|---|---|---|
| 101 | 87, 130, 151, 168, 9 | 40, 47, 49, 50, 0 | 3, 3, 3, 3, 0 |
| 010 | 160, 196, 218, 235, 9 | 52, 57, 59, 60, 0 | 1, 1, 1, 1, 0 |

[Independent ordinary counts](../../checks/lower/ordinary.py) matched all 11,520 predictions for 101 and 11,520 for 010, including 2,408 one-zero-extra exceptions and 2,020 two-zero-extra exceptions. This check uses only the actual and grouped word counts and a separate direct computation of $F$. It does not repeat every coefficient.

[ThreeSlotProofs.lean](../../WangSorting/Lower/ThreeSlotProofs.lean) proves the ordinary-count minima below for **all $M\ge3$** using kernel reduction at six paddings and the earlier padding transfer. The first row is the 374 regression. The reduced column is a separate calculation.

| Old core | Mark from one | $d$ | $H(0)$ | Minimum gain proved in Lean |
|---|---:|---:|---:|---:|
| 10011011011011 | 1 | 8 | 114 | 374 |
| 10110010011011 | 1 | 8 | 87 | 347 |
| 1011011011011001 | 2 | 9 | 160 | 522 |
