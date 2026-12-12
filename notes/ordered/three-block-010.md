# Three blocks in order 010

[Theorem and case split](README.md) · [Counting formula](ledger.md) · [Padding proof](padding.md)

Use the [theorem’s hypotheses](README.md). The old core begins and ends in one, has $p\ge3$ one-runs, and contains $E$ sites beyond one representative per run. The radius is $d=p+E-1$. Duplicating the marked singleton leaves the run order unchanged. Delete one representative per run in the enlarged core. Suppose that the remaining $N=E+1$ sites have colors $0^+1^+0^+$ in order and come from at least six distinct runs. With $M=E+m\ge1$ zeros appended at the end and $m\ge0$, the increase in the cutoff-four gap is at least $N+47$.

The [Lean arithmetic](../../WangSorting/Ordered/ExtraBlockBudget.lean) checks the span bound, the charge and the terminal inequality under the stated counting estimates. The estimates below are written arguments. The reduction to $m=0,1,2,3$ follows from [the padding argument](padding.md).

## Distinct runs use up cut positions

Number the one-runs from 1 to $p$, and label each zero-run by the preceding one-run. In the three blocks of extra sites let $[f,u],[h,t],[v,w]$ be the ranges of occupied run indices. Thus

$$
1\le f\le u<h\le t\le v\le w<p.
$$

Define $a=h-u$, $b=v-t+1$, $c=p-w$. The sizes of these ranges sum to at least six, since every nonunit run has a different index within its own block. Hence

$$
a+b+c+f=p+1-[(u-f)+(t-h)+(w-v)]\le p-2.
$$

All four terms on the left are positive, so $p\ge6$. This improvement is useful even when the extra sites are very far apart.

## Three changes

On the alternating representatives a three-change candidate scores at most $p+1$. A candidate at distance $d+3$ must therefore mismatch all extras. A two-change candidate cannot do this at the same distance. Its colors at extras would need to follow 101, forcing both endpoints to be one. The all-one candidate scores $p-1$ on representatives and reversing an interval adds at most one there. Thus even $p$ is insufficient.

For three changes, the orientation starting in one has $abc$ aligned candidates at distance $d+3$, as in the four-block proof with $k=p$. In the other orientation reflection exchanges $a,b$ and replaces $c$ by $f$. There are $Z=ab(c+f)$ maximizers. A nonaligned candidate at distance $d+2$ improves by flipping a site agreeing next to a cut. This cannot remove a change because no lower rank attains $d+3$. Hence only a single-unit move from a maximizer is possible. Consecutive optimal cut positions for each coordinate are separated by two sites. For the final cut this uses the absence of further extras after $w$. Counting the union of one-step moves separately in the two orientations gives at most $3Z+X$ unaligned candidates, with $X=2ab+(a+b)(c+f)$. The aligned count across both distances is at most $2\binom p3$. Including the second charge allowed for maximizers, the three-change cost $R$ is at most

$$
2\binom p3+4Z+X,\qquad
27Z\le(p-2)^3,\quad 2X\le(p-2)^2.
$$

The first product bound is AM–GM on $a,b,c+f$. For the second, expand $(a+b+c+f)^2-2X=(a-b)^2+(c+f)^2$.

## Two changes

Retain the notation of the [many-run proof](many-long-runs.md). A zero-ended interval cannot cover both extra zero blocks without covering a middle one. Hence its maximum distance is at most $d+2$. Every distance-$d+2$ interval is aligned, agreeing with just one extra. According to the block it misses, the possible endpoints number at most $bc,fc,fa$ respectively, by the same index constraints used in the four-block case. Consequently

$$
U\le bc+f(c+a)\le(b+f)(a+c)-1\le (p-2)^2/4-1.
$$

The weight is at most $d$, since at least two extras are zeros. Write $W$ for the number of aligned intervals at $d+1$, $Q$ for the total interval count at $d+1,d+2$, $U_i$ for those at $d+2$ agreeing at the copy, and $S$ for the sum over extras of the number of aligned intervals mismatching that extra. By the endpoint straightening and double-trim argument there are still at most three optima with both ends trimmable. Hence $U+W\le Q\le4U+W+3$ and

$$
NQ\le4S+4U+(8-3N)W+3N.
$$

Since not all extras have the same color, the number $\Delta$ of triples through the copy is at least $S_i+1$. Indeed even if there is only one opposite extra there is a representative one on the far side of the chosen zero. The fixed-site inequality is therefore $Q\le4\Delta+4U_i+W-1$. Choosing another extra zero gives $4U_i\le p^2$ as in the many-run proof. The old interval refund gives the same bound for the net two-change cost,
$$
C\le (N-1+m)Q+2U-b_mU_i,\qquad b_m=2[m\ge1]+M[m\ge2].
$$
At $m=0,1,2,3$ and $N\ge6$, the residual $(4m-b_m)U_i-m$ is at most $p^2/2-1$. Combining gives
$$
C\le4S+5U+3N+4m\Delta+p^2/2-1.
$$

## Net gain

There are at least $N-1$ pairs of opposite extras. Each produces a different triple using a representative one on the other side of the extra zero. Thus $T'\ge\binom{p+1}3+S+N-1$. The remaining rows of the [ledger](ledger.md) are favorable as in the four-block proof. From $G'-G\ge4T'+4m\Delta-R-C$, the lower bound is
$$
N-3+\frac{p(p-1)(p+4)}3
-5\left(\frac{(p-2)^2}4-1\right)
-\frac{p^2}2-\frac{4(p-2)^3}{27}-\frac{(p-2)^2}2.
$$

For $p\ge6$ this exceeds $N+46$, by expanding at $p=6$. Integrality gives the claim. The six-run span and this calculation are checked in the Lean lemmas named **span**, **three_charge** and **three_blocks**.
