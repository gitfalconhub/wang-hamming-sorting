# All longer runs are one-runs

[Theorem and case split](README.md) · [Counting formula](ledger.md) · [Padding proof](padding.md)

Use the [counting formula](ledger.md). Let $B$ begin and end in one, with $p$ one-runs. Set $E=|B|-(2p-1)$ and $d=p+E-1$. Duplicate a singleton one to obtain $B'$. Assume the doubled core has $b\ge6$ nonsingleton one-runs and every zero-run is a singleton. Their placement and lengths are arbitrary. Append $M=E+m$ zeros to each core, $m\ge0$. Then the increase in the grouping gap at cutoff four and this fixed radius is at least **68**.

The [Lean arithmetic](../../WangSorting/Ordered/OrderedEdgeBudget.lean) checks the grouped correction and the last implication assuming the counting bounds. The height bounds $d+3$ old and $d+4$ new follow from the alternating representatives as in the [many-run argument](many-long-runs.md). All radii and lengths used here are proper. Write

$$
q=p-1,\qquad N=E+1,\qquad w'=p+N=d+2.
$$

The $b$ longer one-runs have $x_1,\ldots,x_b$ sites beyond one representative each. Thus $\sum x_j=N$ and the marked run $t$ has $x_t=1$. The numbers of zeros between these runs are $g_1,\ldots,g_{b-1}\ge1$. Let $g_0,g_b$ count the zeros to their left and right. Set $g=g_0+g_b$ and $s=q-g\ge5$. The zeros in each gap are separated by singleton ones.

## Aligned intervals and triples

An aligned internal interval starts and ends on zeros. Its loss from the maximum distance $d+3$ of a zero-ended two-change candidate is the number of extra ones it covers. Let $U,V,W$ count alignments with losses $0,1,2$. For $0\le a<c\le b$ put $\delta_{ac}=\sum_{a<j\le c}x_j$. Then

$$
U=\sum_{a=0}^b\binom{g_a+1}2,\qquad
V=\sum_{\delta_{ac}=1}g_ag_c,\qquad
W=\sum_{\delta_{ac}=2}g_ag_c .
$$

Let $T'$ count 101 subsequences in the doubled core. Put $T_0=\binom{p+1}3$ and write $T_1,T_2$ for triples containing one or two extra ones. There are no triples with three extras. Then

$$
T_1=NU+\sum_{a<c}(N-\delta_{ac})g_ag_c,\qquad
T_2=\sum_{j=1}^{b-1}g_j L_j(N-L_j),\qquad L_j=\sum_{i\le j}x_i.
$$

Indeed the number of triples through a fixed extra and two representatives is the number of aligned intervals wholly on one side of its one-run. For $l$ zeros to its left the left-side count is $\binom{l+1}2$ and likewise on the right. A triple containing two extras chooses a zero between them. In particular the number $\Delta$ of triples through the inserted site is at least $U$.

## The two-change and grouped corrections

Write $Y_j$ for the doubled zero-ended two-change count at distance $d+j$, and $X_j$ for its old counterpart. A window touching a zero can be shortened to its first and last zeros, gaining one mismatch per removed site. A window not touching a zero contributes only to $Y_1$, with exactly $w'-2$ possible single sites. Define $Y_1^*=Y_1-(w'-2)$. We have

$$
Y_3=U,\quad Y_2\le 2U-g+V,\quad
Y_1^*\le W+2V+U+2s-J .
$$

Here $J$ counts available savings, one for each applicable side. On the left if $x_1=1$, take $g_1$ savings, otherwise zero. On the right if $x_b=1$, take $g_{b-1}$ savings, otherwise zero. To see the bounds, extend aligned intervals by one or two sites.

* A single extension from $U$ has at most two choices, losing $g_0$ left extensions at the first zero and $g_b$ right extensions at the last zero. Extending once on both sides gives at most $U-g$ choices, since no optimum spans both extreme zeros.
* Extending twice on one side needs a neighboring long one-run. Each interior gap gives at most $2g_j$ choices and each exterior gap at most its own size, for at most $2s+g$. Adding the preceding $U-g$ gives $U+2s$.
* There are at most $2V$ single extensions from loss one. If $x_1=1$ and $g_0>0$, the $g_1$ alignments from the first zero to gap 1 already use the first zero and cannot extend left. If $x_1=1$ and $g_0=0$, the initial one-run has length two and a two-site left extension out of gap 1 would touch the core endpoint. These give the left saving in $J$. Reflect for the right saving.

The doubled one-change count at $d+2=w'$ is $g$. Indeed the prefix or suffix of candidate ones must have zero surplus of zeros over ones. The old one-change count at $d+2$ vanishes. The grouped and constant rows in the new gap minus the old one give

$$
M(N-p)-q(3-N).
$$

This follows by expanding the grouped correction with $w'=d+2$ and $w=d+1$. On both sides the additional term for $m\ge1$ is $-Mq-\binom q2$, so it cancels. The constant $q(N-3)$ is favorable and may be discarded.

Put $Q=Y_1^*+Y_2+Y_3+2q-g$. The addition $2q-g$ combines the all-one intervals with the one-change and grouped rows. Thus

$$
Q\le 4U+3V+W+4s-J .
$$

Let $P$ count intervals in $Y_2$ splitting the copied pair. Any such interval is a one-step extension from an optimum towards the mark, so $P\le g_{t-1}+g_t$. Contracting all other $Y_2$ and all $Y_3$ gives distinct old windows at distances $d+1$ or $d+2$, and all $Y_3$ contract to $X_2$. Therefore $X_2\ge U$ and $X_1+X_2\ge Y_2+U-P$.

After discarding $q(N-3)$ the combined cost of these rows is at most

$$
M C_m+7U+2V-2g,\qquad
C_m=Q+[m\ge1]\,(Y_2+U-X_1-X_2)+[m\ge2]\,(U-X_2).
$$

Indeed the fixed fee is $2Y_2+(3+2[m\ge1])U-2[m\ge1]X_2$. In particular $C_m\le Q+P$. Also $C_m\le4\Delta$ for $m\ge2$. To see this, the coefficients are identical from $m=2$ onwards. From $m=3$ onwards every fixed term of the ledger, including the four-change slab, has stabilized. The nonnegative slope from the [padding argument](padding.md) is therefore $4\Delta-C_m$.

Subtract the triple gain $4m\Delta$ from this cost. At $m=0$ the multiplier is $N-1$. At $m=1$ use $M=N$ and $\Delta\ge U$. At $m\ge2$ cancel $m C_m$ against $4m\Delta$ and use the remaining multiplier $N-1$. For clarity put $A=4U+3V+W+4s+g_{t-1}+g_t-J$. Then $4U\le A$ since $J\le s$, and $C_m\le A$. The expression $MC_m-4m\Delta$ is at most $(N-1)A$ for $m=0$ or $m\ge2$, and at most $NA-4U$ for $m=1$. With the fixed fees this gives the common bound

$$
4NU+3U+(3N+2)V+NW+4Ns+N(g_{t-1}+g_t-J)-2g .
$$

## Paying the cost beyond $3U$

For every $a<c$ the coefficient of $g_ag_c$ in $4T_1-4NU-(3N+2)V-NW$ is

$$
c_{ac}=\begin{cases}
N-6&\delta_{ac}=1,\\
3N-8&\delta_{ac}=2,\\
4(N-\delta_{ac})&\delta_{ac}\ge3 .
\end{cases}
$$

All are nonnegative. We claim

$$
4T_2+\sum_{a<c} c_{ac}g_ag_c\ge 4Ns+N(g_{t-1}+g_t-J).
$$

For a gap $1\le j<b$ with at least two extras on each side, $4L_j(N-L_j)\ge8(N-2)\ge5N$, enough even when adjacent to the mark. The only interior gaps left to pay are gap 1 with $x_1=1$ and its reflection. For gap 1 the contribution is $4(N-1)g_1$, leaving $4g_1$ plus a possible $Ng_1$ if adjacent to the mark. If $t=1$ the latter is already covered by $NJ$. If $t=2$ then $x_2=1$ and the pair $(1,2)$ contributes at least $(N-6)g_1$. Thus at most $10g_1$ remains. The pair $(1,3)$ pays it since $\delta_{13}\ge2$, and if $\delta_{13}\ge3$ there are at least $b-2\ge4$ extras outside. Its reflection pays the right side. These pairs are distinct even at $b=6$.

The exterior gap 0 needs payment only if $t=1$. Then $(0,1)$ supplies at least $(N-6)g_0$ and $(0,3)$ supplies at least $4(b-3)g_0$. Reflect for gap $b$. None of these pairs were used above. This proves the claim. The cost remaining after all extra triples and $4m\Delta$ is at most $3U$.

## Three cuts and a compensating four-cut family

Let $R$ be the net three-change cost and $F'-F$ the increase in the zero-ended four-change slab. Write $Z$ for the number of three-change candidates at $d+3$ in the new core. Each such candidate contracts to a distinct three-change candidate at $d+2$ in the old core. In fact its cuts are flanked by mismatches, since flipping an agreement beside a cut would improve the global maximum for at most three changes. Thus no cut splits the copies. The old refund pays the second copy of $Z$ when $m\ge1$.

For a candidate starting in one, let $j$ be the number of zeros in its initial interval of ones, and let $r,\ldots,l$ be the consecutive zeros in its second interval of ones. The first interval has surplus at most zero and the second at most one. To reach distance at least $d+2=w'$ the second interval must touch a zero. If it did not, it would have strictly negative surplus. For $1\le j<r\le l\le q$ the most favorable intervals end at zero $j$ and cover exactly from zero $r$ through zero $l$. Their combined surplus is one minus the number of extra ones they include. Each outward movement of a cut into a one-run costs one. Thus there is at most one choice of cuts reaching the threshold unless the optimum has surplus one, in which case there are at most four choices. If $j=0$ the first interval must consist of one site and the second must be optimal, giving at most $U$ choices. Counting both orientations gives

$$
R\le 2\binom p3+3Z+2U,\qquad
Z=\sum_{a\in\{0,b\}}\left[\binom{g_a+1}3+g_a\left(U-\binom{g_a+1}2\right)\right].
$$

Indeed the initial nonempty zero segment of an optimum lies in the initial gap. Its second interval can be in the rest of that gap or any other gap.

Every old slab candidate survives by copying its bit at the mark. Additional doubled candidates at $d+1$ that mismatch both copies contract to distance $d$, outside the old slab. To produce these choose four distinct zeros in a gap, or two distinct zeros in each of two different gaps. Place one cut immediately before or after each selected zero, with initial and final candidate bit zero. The two intervals exclude all long ones. For a pair of cuts in one gap, the number of zeros minus ones in the enclosed interval has generating polynomial $x^{-1}+2+x$ over the four choices. There are four choices across both intervals with combined surplus $-1$. Also choose three distinct zeros in one gap and use both cut slots at the middle zero. The middle zero is excluded from both intervals. Include exactly one of the two outer zeros for total surplus $-1$, giving two choices. All choices give distinct candidates since each cut slot belongs to a unique zero. Hence

$$
F'-F\ge \sum_a f(g_a)+4\sum_{a<c}\binom{g_a}2\binom{g_c}2,
\qquad f(u)=4\binom u4+2\binom u3 .
$$

## Final bound

For either exterior gap of size $a$,

$$
3\binom{a+1}3-f(a)=a(a-1)(-a^2+6a+1)/6\le9a^2/8
$$

by checking $0\le a\le6$, with nonpositive left side thereafter. The joint contribution of the two exterior gaps $a,c$ to $3Z-(F'-F)$ is at most $ac(2+5g/2-ac)\le(2+5g/2)^2/4$. With both diagonal terms this is at most $3g^2+7$ by completing the square. An exterior size $a$ and interior size $u$ contribute together at most

$$
au\left(\tfrac32(u+1)-(a-1)(u-1)\right)\le3au+\tfrac32u(u-1).
$$

Here $a(5/2-a)\le3/2$ for nonnegative integers. The interior gaps comprise at least five positive integers summing to $s$, so $\sum_{1\le j<b}g_j(g_j-1)\le(s-4)(s-5)$ and their distinct pair products sum to at least $4s-10$. These give

$$
\begin{aligned}
3Z-(F'-F)&\le3g^2+7+3gs+3(s-4)(s-5),\\
5U&\le5\binom{q+1}2-5gs-20s+50.
\end{aligned}
$$

Adding and using $8gs+47s-40q-35=(s-5)(8g+7)\ge0$ gives $3Z-(F'-F)+5U\le 11q^2/2-75q/2+82$. The gain is consequently at least

$$
4T_0-2\binom p3-11q^2/2+75q/2-82
=q(q+1)(q+5)/3-11q^2/2+75q/2-82.
$$

This polynomial is increasing for $q\ge5$ and equals 68 at five. This proves the stated margin.
