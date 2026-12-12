# Three blocks in order 101

[Theorem and case split](README.md) · [Counting formula](ledger.md) · [Padding proof](padding.md)

Let $B$ begin and end in one, with $p\ge3$ one-runs. Mark a singleton run in $B$, duplicate its bit to give $B'$, and append $M\ge1$ zeros to each core. Put $E=|B|-(2p-1)$, $N=E+1$, $d=p+E-1$, and assume $2d<|B|+M$. Let $G$ be the number of ordinary binary words with at most four changes within distance $d$ of the same-weight grouped center minus the corresponding number about the given center.

Suppose **at least six runs of $B'$ have length at least two**. Read their colors in order, omitting every singleton. Suppose this list consists of a nonempty block of ones, a nonempty block of zeros, then a nonempty block of ones. Then

$$
G(B'0^M)-G(B0^M)\ge20.
$$

The proof uses the [counting formula](ledger.md) and [padding argument](padding.md). [Lean](../../WangSorting/Ordered/OrderedMiddleBudget.lean) checks the arithmetic assuming the geometric estimates below.

## Spans and triples

Choose one representative per run of $B'$, taking the old bit of the duplicated pair. Call all other sites extras, including the inserted bit $i$. There are $X,L,Y$ extras in the three consecutive color blocks, with $X+L+Y=N$. Let $r_1,r_2,r_3$ count the nonunit runs in those blocks. Index one-runs $1,\ldots,p$, and zero-runs $1,\ldots,p-1$ following the corresponding one-runs. Write $H,h$ for the first and last nonunit one-run indices of the first block, $f,g$ for the first and last nonunit zero-run indices, and $k,K$ for the first and last nonunit one-run indices of the final block. Set

$$
a=f-h+1,\quad b=k-g,\quad s=a+b,\quad x=H-1,\quad y=p-K,\quad t=x+y .
$$

Then $a,b\ge1$ and

$$
s+t=p-[(h-H)+(g-f)+(K-k)]\le p-3.
$$

On the alternating representatives the mismatch bounds at ranks at most four, three and one are $p+2,p+1,p$, respectively. This follows by splitting at candidate cuts, since every constant piece has at most one more mismatch than agreement and the length is odd. Thus the old height is at most $d+3$. Write $M=N-1+m$. The padding argument reduces the proof to $m=0,1,2,3$.

Let $D=\binom p2$. An aligned window is the interval from the first site of zero-run $j$ through the last of zero-run $v$, with $1\le j\le v\le p-1$. Its indicator has distance $p+1$ on representatives, hence $d+3$ minus the number of agreeing extras in the new core. For each extra $z$, let $S_z$ count aligned windows mismatching that extra. This also counts the 101 triples using $z$ and two representatives, since for zero-run $j$ it is $j(p-j)$ and for one-run $j$ it is $\binom j2+\binom{p-j+1}2$.

Let $T'$ count all new triples and $\Delta$ the triples using $i$. Let $T_2,T_3$ count triples with exactly two or three extras. Then

$$
T'=\binom{p+1}3+\sum_z S_z+T_2+T_3.
$$

The pairs of extras from different blocks and one further representative give

$$
T_2\ge XL(b+r_3-1)+YL(a+r_1-1)+XY(s-1+r_2-1),\qquad T_3=XYL .
$$

Indeed a left extra one and an extra zero can be followed by at least $p-g\ge b+r_3-1$ representative ones. The other side is reflected. Two extra ones from opposite blocks have at least $k-h=s-1+g-f$ representative zeros between them. These same choices through $i$ give $\Delta\ge S_i+s+1$. For a marked zero use one extra one on each side and the triple with both. For a marked one use an opposite extra one, an extra zero, and the triple with all three extras.

In particular

$$
4(T_2+T_3)-(4s+3)(N-1)\ge9. \tag{1}
$$

To see this, discard the three span bonuses temporarily. The remaining expression $XLb+YLa+XY(s-1)+XYL$ equals $2s$ when $X=Y=L=1$ and grows by at least $s+1$ per added extra. The bonuses contribute at least $r_1+r_2+r_3-3\ge3$, and $N\ge6$. Substitution proves (1).

## The saturated intervals

Use $U,W,V$ for counts of aligned windows agreeing with zero, one and two extras respectively. Thus $U+W+V\le D$. We have $U=ab$, since the optimum left index may be any $j\in[h,f]$ and the right index any $v\in[g,k-1]$. Write $D_1,D_2$ for counts of **all** internal windows at distances $d+2,d+1$, respectively. All windows in $U,D_1,D_2$ touch a zero since the new weight $w'=d+2-L$ is at most $d+1$. Straightening an endpoint to the edge of the first or last touched zero-run improves distance by exactly the number of sites moved. Thus

$$
D_1\le W+2U+s .
$$

Indeed each optimum admits at most two outward extensions by one, plus trims at the first or last nonunit zero-run. These trims occur at most $b$ and $a$ times respectively.

Use $B_0,B_1$ for the old counts at $d+2,d+1$ respectively. Set $I=[m\ge1]$, $J=[m\ge2]$. The combined cost of the two-change windows and the constant and grouped corrections, directly from the ledger, equals

$$
M Q_m+2D_1+(3+2I)U-2I B_0+Z_g ,
$$

where

$$
Q_m=U+D_1+D_2+I(U+D_1-B_0-B_1)+J(U-B_0)+P_g.
$$

Here $P_g=Z_g=0$ if $L\ge2$. If $L=1$ then the new core has $p$ zeros and $w'=d+1$. The grouped correction gives $P_g=p$, $Z_g=D$ except when $I=1$ and the mark is zero, in which case the old correction is also present and $P_g=1$, $Z_g=p-1$. Thus $Z_g\le D$. Neither side has a one-change contribution at $d+2$, by the representative bound on the old side and the need to mismatch all three extra blocks on the new side.

Each optimum mismatches the copies, so contraction gives distinct old optima and $B_0\ge U$. We prove

$$
Q_m\le4U+4W+V+4s+3,\qquad
mQ_m\le4m\Delta+W . \tag{2}
$$

## Refunds at the marked site

For $m\ge1$, contract every nonsplit window in $U,D_1$, meaning the candidate takes equal values at the two copies. These contract injectively to old internal windows at $d+2$ or $d+1$, since copying the candidate bit recovers the window. The copies cannot be the only ones lost under contraction. A split in $D_1$ arises by a one-site motion from an optimum at a marked boundary. Write $P$ for the split count. Thus $U+D_1-B_0-B_1\le P$.

Moreover, every window of $D_2$ agreeing at **both** copies contracts to distance $d+1$ and gives a further refund disjoint from those already counted. Write $W_i,V_i$ for aligned windows in $W,V$ agreeing at $i$. Each $W_i$ window has both copies agreeing, and every one-step motion of it still agreeing on both copies gives such a refund in $D_2$. In fact all one-step motions keeping that alignment preserve both agreements. If the mark is a zero, it is outside the interval and an outward move only enters a one-run. If it is a one, it lies between touched zero-runs and neither trim reaches it. The $V_i$ windows are also refunded. Finally $B_0\ge U+W_i$ by contracting these aligned optima and runners-up. Hence for $m\ge1$ we may omit $V_i$ and all motions from $W_i$ in $D_2$, and for $m\ge2$ omit $W_i$ itself from $D_1$. For $m=1$ retain $W_i$ itself once.

The remaining split term $P$ can be charged together with the two-site motions from $U$. A split trimming a marked zero uses a zero-run of length two, precluding a two-site trim with that alignment. A split extending into a marked one likewise has a compensating two-site extension into both marked ones if the mark is internal. That extension agrees at both copies and is refunded via $B_1$ as above. These extensions have alignment in $U$, so do not overlap the refunds already used for $W_i,V_i$. If the marked one is a core endpoint the two-site extension is forbidden and the split takes its place. This argument also applies if both terminal zero-runs coincide. At $m=0$ there is no split term and no refunds are required.

## Counting motions for (2)

First consider $L\ge2$. In $U+D_1+D_2$ the optima and their first motions cost at most $3U+s$. Mixed one-step motions on opposite sides add at most $U+s+1$, by multiplying the two bounds $1+[j=f]$ and $1+[v=g]$ and summing over optima. A two-site trim needs a terminal nonunit zero-run, so has at most $s$ choices across all optima. A two-site extension requires an adjacent nonunit one-run, hence $j=h$ or $v=k-1$, again at most $s$ choices. These last two budgets absorb $P$ after the preceding refunds. In total this gives $4U+4s+1$.

Each aligned runner-up in $W$ supplies itself and at most three motions unless both ends are trimmable. There are at most two runners-up with both ends trimmable. Indeed the first and last nonunit zero-runs as terminals give an optimum, and omitting one of those runs leaves only two possible pairs of nonunit terminals. Thus $W$ and its motions cost at most $4W+2$. The remaining aligned windows contribute $V$.

If $L=1$, the sole nonunit zero-run has length two. Both ends of a runner-up cannot be trimmable, since that would select exactly this zero-run and give an optimum. At the optima no two-site trim is allowed. There are $p-2$ windows in $W$ consisting of a singleton zero-run, each costing at most three including its motions. If the mark is a one or $m=0$, these windows are retained and save $p-2$ in addition to the missing two-site trims. There is no charged split trim. The total including $P_g=p$ is at most

$$
4U+3s+1+4W-(p-2)+V+p\le4U+4W+V+4s+3.
$$

For a zero mark and $m\ge1$, keep the budget $s$ for possible split trims and take $P_g=1$. This costs at most $4U+4s+1+4W+V+1$.

These counts prove the first bound in (2). For $m\ge1$ they also prove the more precise bound

$$
Q_m\le4U+4(W-W_i)+(V-V_i)+4s+3+[m=1]W_i.
$$

Indeed the windows removed by the refunds above are counted nowhere else, and the $p-2$ savings were only used when the corresponding windows were retained. Since $S_i\ge U+W-W_i+V-V_i$ and $\Delta\ge S_i+s+1$, this proves the second bound in (2).

## Paying the two-change and grouped terms

Each aligned window in $U,W,V$ mismatches $N,N-1,N-2$ extras respectively. Since $N\ge6$,

$$
(N-1)(4U+4W+V)\le4\sum_z S_z-4U .
$$

Using $M=N-1+m$, (1), (2), $B_0\ge U$ and the bound on $D_1$, the entire two-change and grouped cost is at most

$$
4\sum_z S_z+4(T_2+T_3)+4m\Delta+3U+3W+2s+D-9 . \tag{3}
$$

## The three-change cost

At distance $d+3$ a three-change prefix must mismatch all extras and align its cuts, since shifting a cut at an agreement would improve the distance. If it starts in one, its attached ones interval ends at a zero-run strictly before $H$, and its remaining internal ones interval is any optimum in $U$. Conversely every such choice works. Reversal handles the opposite orientation. Thus the number at $d+3$ is $Z=(x+y)ab$.

Among all candidates with three changes, at most $2\binom p3$ have every cut flanked by mismatches. In each orientation the terminal zero-run of the attached interval and the two internal zero-run endpoints determine the cuts, with indices $j<v\le w$. Of these candidates $Z$ have distance $d+3$. Each remaining candidate at $d+2$ that lacks this alignment improves at some cut to distance $d+3$. If three changes remain, count the reverse moves as follows. The three cut ranges for the first orientation have sizes $x,a,b$, and successive legal positions in each range are two sites apart since the intervening runs are singleton. Thus moving one cut by one site from an optimum gives at most

$$
(x+1)ab+x(a+1)b+xa(b+1)
$$

candidates, an upper bound also when $x=0$. The reflected estimate uses $y$. If the improvement removes a change, the resulting two-change candidate must be an optimum in $U$ obtained by flipping the agreeing endpoint one to zero. This gives at most $2U$ further possibilities. Removing two changes could not attain $d+3$ by the one-change bound. As each $d+3$ prefix costs at most two units, the full three-change cost is bounded by

$$
2\binom p3+4tab+ts+4U . \tag{4}
$$

## The resulting margin

The four-change middle-slab count cannot decrease under copying the marked candidate bit. Thus subtracting (3) and (4) from $4T'+4m\Delta$, and using $U+W\le D$, leaves at least

$$
2\binom p3-4tab-ts-4ab-2s+9.
$$

Set $q=p-3\ge2$. Since $a+b+t\le q$, we have $tab\le q^3/27$ and $ts+4ab\le ts+s^2\le q^2$. The lower bound is at least

$$
5q^3/27+q^2+5q/3+11,
$$

which exceeds 19 for $q\ge2$. All counts are integers. The resulting margin of 20 carries over to every proper padding by the padding argument.
