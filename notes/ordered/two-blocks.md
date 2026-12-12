# Two blocks in order 01 or 10

[Theorem and case split](README.md) · [Counting formula](ledger.md) · [Padding proof](padding.md)

Use the [theorem’s hypotheses](README.md) with $p$ one-runs, $E$ old extras, radius $d=p+E-1$ and padding $M=E+m\ge1$ for $m\ge0$. Now suppose the list of nonunit runs in the **doubled** core has at least six letters, with a nonempty block of zeros followed by a nonempty block of ones. Either color can be marked. Then the gain is at least **49**. Reversing the core handles the opposite order by reversal and circular rotation at an even cutoff. The proof uses the [three-block proof's refund argument](ordered-middle.md) with a new boundary estimate and an explicit four-change family.

## Notation for the two-block case

Write $r,t$ for the numbers of long zero- and one-runs respectively, $L,Y$ for the numbers of extra zero and one sites, and $N=L+Y=E+1$. Thus $r+t\ge6$, $L\ge r\ge1$, $Y\ge t\ge1$. Number one-runs from 1 to $p$ and zero-runs from 1 to $p-1$, with zero-run $j$ following one-run $j$. The nonunit zero-runs have indices from $f$ to $g$ inclusive of their extremes, and the nonunit one-runs from $k$ to $K$, where $g<k$. Write $u_j$ for the successive differences of the $r$ long zero-run indices and $v_j$ for the successive differences of the $t$ long one-run indices. Set

$$
a=f,\qquad b=k-g,\qquad c=p-K,\qquad
h=\sum u_j+\sum v_j,\qquad p=a+b+c+h .
$$

Here $a,b\ge1$, $c\ge0$ and $h\ge4$. We need only $0\le m\le3$ by the [padding argument](padding.md). The old height bound follows from the alternating representatives.

Let $D=\binom p2$ and $U,W,V$ count aligned windows in the doubled core with losses $0,1,2$ from distance $d+3$ respectively. The window from zero-run $j$ through zero-run $l$ has loss equal to the number of extra zeros outside plus extra ones inside. Thus $U=ab$ from $1\le j\le f$ and $g\le l<k$. Let $T_1,T_2$ count triples 101 with one and two extras. There are no triples with three extras. As in the [three-block proof](ordered-middle.md), a fixed extra $x$ gives $S_x$ triples with two representatives where $S_x$ counts the aligned windows mismatching it. Thus

$$
T_1\ge NU+(N-1)W+(N-2)V,\quad
T_2\ge aLY+Y\binom r2+(Y-1)\sum v_j .
$$

Indeed every extra zero with an extra one has at least $a$ earlier representative ones. One extra in each of the $r$ long zero-runs gives at least $0,1,\ldots,r-1$ further choices per extra one. At each spacing $v_j$, every one of its $v_j$ representative zeros separates two nonempty groups of extra ones, giving at least $Y-1$ pairs. The triple count $\Delta$ at the inserted extra $i$ satisfies $\Delta\ge S_i+a$ by using an opposite extra.

## Window cost with a free left edge

Use $D_1,D_2$ for all doubled zero-ended two-change counts at $d+2,d+1$, and $B_0,B_1$ for their old counterparts. Put $I=[m\ge1]$, $J=[m\ge2]$, and $\epsilon=[L=1]$. Every counted window touches a zero since $w'=d+2-L\le d+1$. There are exactly $b$ one-change candidates at $d+2$ on the new side. Their initial interval of ones must cover every extra zero and no extra one, ending on a zero with index $g,\ldots,k-1$. A terminal interval cannot realize that order. There are none at $d+2$ on the old side. The combined cost of these rows and grouped corrections from the [ledger](ledger.md) is

$$
M Q_m +2D_1+(3+2I)U-2I B_0+Z_g,\qquad
Q_m=U+D_1+D_2+I(U+D_1-B_0-B_1)+J(U-B_0)+P_g-b .
$$

Here $(P_g,Z_g)=(0,0)$ if $L\ge2$. If $L=1$ then $(P_g,Z_g)=(p,D)$, except that for a marked zero and $m\ge1$ one has $(1,p-1)$. In all cases $Z_g\le D$.

We claim

$$
D_1\le W+2U+a,\qquad Q_m\le4U+4W+V+4a+\epsilon,
\qquad mQ_m\le4m\Delta+W+3\epsilon .
$$

Straighten each endpoint to the first or last touched zero-run edge. A single movement costs a mismatch per site. Optima have at most $2U-b$ one-step extensions since a window beginning at the first zero cannot extend left. They have at most $a+b$ one-step trims since only the outer long zero-runs are trimmable. This gives the bound on $D_1$.

For the other bounds first record precisely the [contraction refunds](ordered-middle.md). Every optimum contracts to an old optimum. Every nonsplit $D_1$ contracts injectively to $B_0$ or $B_1$ alongside those optima. A split $D_1$ arises by a single boundary move on the duplicated pair from an optimum. A $D_2$ window agreeing at both copies contracts to $B_1$ and gives a disjoint refund for $m\ge1$. In particular all one-site motions of a window in $W$ agreeing at $i$ are refunded, since they still agree at both copies. For a marked zero this window misses that zero-run, and for a marked one the copies are between touched zeros. All aligned windows in $V$ agreeing at $i$ are refunded as well. Finally each aligned window in $W$ agreeing at $i$ contracts to $B_0$ in addition to the $U$ optima, so these windows themselves are refunded for $m\ge2$. Denote their counts in $W,V$ by $W_i,V_i$.

The optima together with their first motions cost at most $3U+a$. Mixed one-site motions of both endpoints cost at most $U+a$, since the sums of the permitted left and right movements over their independent ranges are at most $a-1+1=a$ and $b+1$. Two-site trims cost at most $a+b$, and two-site extensions require an adjacent long one on the right, giving at most $a$. These last budgets include any charged split. A split at a marked zero replaces a two-site trim unavailable on that length-two run. A split at a marked one replaces a two-site extension that either is impossible or is refunded by agreement on both copies. Such an extension has optimum alignment, so its refund is separate from those on $W_i,V_i$. Subtracting the one-change count $b$ leaves at most $4U+4a$.

For $L\ge2$ an aligned runner-up in $W$ together with its first movements costs at most four unless both terminal zero-runs are nonunit. A double-trim possibility occurs only when omitting just the first or just the last nonunit zero-run. Indeed two such terminals exclude every extra one. At each end there is at most one exceptional window and the omitted run must have exactly one extra. Its length two precludes a two-site trim from the optima on that side, saving at least one. If that missing trim budget already pays for a split, the omitted run is the mark and $m\ge1$. Then all motions of this runner-up are refunded. The aligned runner-up itself can still cost one at $m=1$. This pays both exceptions even if there are only two long zero-runs.

For $L=1$ a runner-up cannot have both terminals trimmable. For a one mark or $m=0$ all two-site trim budgets $a+b$ are unused. The $p-2$ aligned windows consisting of a single singleton zero are in $W$ and cost at most three each. These savings apply also with the refunds above since the windows are retained when the mark is one. Together $a+b+p-2\ge p$ pays $P_g$. For a marked zero and $m\ge1$ keep the trim budget for splits and allow $P_g=1$.

Thus for $m\ge1$ the sharper bound is

$$
Q_m\le4U+4(W-W_i)+V-V_i+4a+\epsilon+[m=1]W_i .
$$

Since $S_i\ge U+W-W_i+V-V_i$ and $m\le3$, this proves the claimed estimates.

Now $(N-1)(4U+4W+V)\le4T_1-4U$. Also

$$
4T_2-(4a+\epsilon)(N-1)-3\epsilon\ge40.
$$

Indeed the left side is at least $4a(L-1)(Y-1)+4Y\binom r2+4(Y-1)(t-1)-\epsilon(N+2)$. For $L=1$ one has $t\ge5$ and the estimate is at least $15Y-19\ge56$. Otherwise for $r=1,2,3,4,\ge5$ the bounds are respectively $80,64,68,64,40$ by $t\ge\max(1,6-r)$. Using $B_0\ge U$, the total cost through the window rows is therefore at most

$$
4T_1+4T_2+4m\Delta+3U+3W+2a+D-40.
$$

## Three-change accounting

Write

$$
A=\binom a2,\qquad T=\sum_j\binom{u_j+1}2+\sum_j\binom{v_j+1}2+\binom{c+1}2 .
$$

The number of three-change candidates at distance $d+3$ is

$$
Z=b(A+T)+\binom{b+1}3+abc .
$$

For candidates starting in one, denote by $j$ the final touched zero-run in the initial interval, and $l,v$ the first and last touched zero-runs in the internal interval. Maxima align on zero-runs, covering all extra zeros and avoiding every extra one. There are three possibilities.

* $j<f$ gives $1\le j<l\le f$ and $g\le v<k$, contributing $bA$.
* $f\le j<g$ puts $j$ between successive long zeros with indices $e,e+u_i$. Here $e\le j<l\le e+u_i$, and $g\le v<k$, contributing $b\binom{u_i+1}2$ per spacing.
* $g\le j<k$ leaves the internal interval either in $j<l\le v<k$ or in a gap beyond the first long one, including the final gap. These contribute $\binom{b+1}3$ and $b(\sum\binom{v_i+1}2+\binom{c+1}2)$.

The other orientation has its attached interval after the last long one and an internal optimum, giving $abc$.

For either orientation, attaining at least $d+2$ requires an internal interval touching zeros. Otherwise the attached interval has surplus at most $L$ and the internal one strictly negative, whereas the sum needs to be at least $L$. If the attached interval contains no zero it must consist of just one site, with internal optimum, giving at most $2ab$ possibilities in both orientations. The intervals cannot share a touched zero-run since merging across the omitted zeros would give a single attached interval of surplus strictly greater than $L$.

Thus for each triple of touched indices there is at most one aligned candidate, and only the $Z$ maxima can have any extra motions. At most three extensions into adjacent ones are possible per maximum. The number of possible trims within long zeros is at most

$$
H=b(a-1+2\sum u_j)+A+T+\binom b2+c(a+b).
$$

In the first case the internal start can trim at $f$ in $b(a-1)$ ways and its end at $g$ in $A$ ways. In the second case the first two cuts each permit $bu_i$ trims, and the last permits $\binom{u_i+1}2$. In the third case only $j=g$ permits a trim, with $\binom b2+\sum\binom{v_i+1}2+\binom{c+1}2$ choices. In the other orientation the internal endpoints give $c(a+b)$. Each maximum contracts to a distinct old candidate at $d+2$, refunding its second fee for $m\ge1$. Hence the net three-change cost is at most

$$
2\binom p3+3Z+2ab+H .
$$

## Four cuts and the margin

Put $H_* = 2[f=g]\,(\sum_j\binom{v_j}2+\binom c2)$. For the four-change slab increase we have the lower bound

$$
F'-F\ge F_* - H_*,\qquad F_*=4b\binom{a-1}3+4a\binom{b-1}3+
4ab\left[\sum_j\binom{u_j-1}2+\sum_j\binom{v_j}2+\binom c2\right].
$$

Choose four ordered zero-run indices for the four cuts, starting with candidate bit zero. They are distinct subject to the single exception below. For a starting cut use the two slots immediately before and after the first zero of that run. For an ending cut use the same two slots around the last zero. The displayed terms correspond in order to these choices.

* Choose three zeros strictly before $f$ and the fourth from $g,\ldots,k-1$.
* Choose the first from $1,\ldots,f$ and three strictly between $g$ and $k$.
* Choose the first from $1,\ldots,f$, both middle indices strictly between successive long zero-runs, and the last from $g,\ldots,k-1$.
* Choose the first two from $1,\ldots,f$ and $g,\ldots,k-1$ respectively, and two in the same gap between long one-runs or in the last gap.

The fully aligned two intervals cover all extra zeros and avoid all extra ones, with distance $d+4$. Moving three of their cuts inward one site gives four distinct candidates at $d+1$ when the indices are distinct. Cuts stay ordered since consecutive selected zero-runs are separated by a one.

In the last family alone, if $f=g$ the first two indices may both equal $f$. The first interval is then exactly the sole nonunit zero-run. Trimming both ends could erase it when its length is two. Retain only the two choices moving one of those two cuts inward and moving both later cuts inward. The retained first interval is nonempty, since its initial length was at least two. The second retains at least one intervening one because its two zero-runs are distinct. This accounts for the subtraction $H_*$. Each cut together with its direction determines the corresponding zero-run, so all retained choices are disjoint. They mismatch both copies or split them, since a long zero-run at an endpoint loses at most one site. A nonsplit candidate contracts to distance $d$, and no split candidate is in the image of copying the old candidate bit. Thus all are additional to the injected old slab.

Since $U+W\le D$ and $4\binom{p+1}3-4D=4\binom p3$, the gain is at least

$$
2\binom p3-2a-2ab-3Z-H+F_*+40-H_*.
$$

The following simple estimates give a bound uniform in the spacings.

$$
\begin{aligned}
4\binom a2-4\binom{a-1}3 &\le 7(a-1),\\
3\binom{b+1}3+\binom b2-4\binom{b-1}3 &\le3b(b-1),\\
4\binom{u+1}2-4\binom{u-1}2 &=8u-4\quad(u\ge1),\\
4\binom{v+1}2-4\binom v2 &=4v .
\end{aligned}
$$

The first two follow by expansion, with $a=1,b=1$ immediate. Apply $3b+1\le4b$ and $a\ge1$. Each spacing $u$ then costs at most $b(10u-4)$ including its trim term, and each $v$ at most $4bv\le b(10v-4)$. There are at least four spacings. Consequently

$$
3Z+H-F_*\le
8b(a-1)+3b(b-1)+4bc+10bh-16b+3abc+c(a+b).
$$

Set $x=a-1$, $y=b-1$, $z=h-4$, $l=x+y+c+z$. Then $p=6+l$. Expanding the gain lower bound yields

$$
52+\frac{74l}3-12x-29y-9c-10z+
5l^2-10xy-4xc-8yc-3y^2-10yz+\frac{l^3}3-3xyc-H_* .
$$

The two cubic terms together are nonnegative by AM–GM. Since $\sum(v_j-1)\le z$, the correction $H_*$ is at most $z^2+z+c^2-c$. The quadratic part before correction is at least $2y^2+5z^2+5c^2$ and the linear part at least $-13y/3+z$. Hence the gain is at least $52+2y^2-13y/3>49$, proving the asserted margin.

The [Lean arithmetic](../../WangSorting/Ordered/OrderedEdgeBudget.lean) includes the penalty for coincident zero-run indices and checks the numerical margin under the stated counting bounds.
