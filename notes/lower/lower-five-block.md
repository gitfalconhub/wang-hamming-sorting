# One radius lower for the doubled color order 10101

Let $B$ start and end in one with $p\ge3$ one-runs. Put $E=|B|-(2p-1)$ and $d=p+E-2$. Duplicate any singleton in the core, giving $B'$, and append $M\ge1$ zeros to both cores with $2d<|B|+M$. Write $G$ for the cutoff-four ordinary ball count at the grouped center of the same weight minus the count at the center itself, at radius $d$.

Remove one representative per run from $B'$, keeping the original marked bit as its representative. Assume the remaining **extras** form exactly five nonempty constant blocks, of colors 10101. Then the written argument below gives

$$
G(B'0^M)-G(B0^M)\ge1 .
$$

The number, lengths and spacing of the nonunit runs within those five blocks are arbitrary. The proof uses the [signed fee ledger](lower-radius.md) and a modification of the [three-cut argument](lower-radius-combinatorics.md). These additional counting arguments have not been formalized in Lean.

## The five selected sites

Write $N=E+1$ for the number of extras, $i$ for the inserted extra, and $m=M-(N-3)\ge0$. Index the one-runs $1,\dots,p$, and the zero-runs $1,\ldots,p-1$ immediately following the indicated one-runs. Select an extra in each of five runs as follows.

| Block | Run index | Selection |
|---|---|---|
| First ones | $f$ | Last nonunit one-run in this block |
| First zeros | $h$ | First nonunit zero-run in this block |
| Middle ones | $v$ | Any nonunit one-run in this block |
| Last zeros | $k$ | Last nonunit zero-run in this block |
| Last ones | $g$ | First nonunit one-run in this block |

Thus $1\le f\le h<v\le k<g\le p$. Define six widths, using $B_0$ solely for a width,
$$
 A=h-f+1,\quad B_0=v-h,\quad C=k-v+1,\quad D=g-k,\quad F=f-1,\quad H=p-g .
$$
Set $x=A+D$, $y=B_0+C$, $s=x+y$, $z=F+H$, $S=s+z=p+1$, and $r_0=2x+y\le2p$. The first four widths are positive. The last two may vanish.

On the alternating representatives the rank bounds for at most one, three and four changes are $p,p+1,p+2$ mismatches, since each constant piece has surplus at most one and the representative count is odd. On the selected sites one change loses at least two opportunities to mismatch, and three changes lose at least one. A two-change 11 candidate scores at most $p$ on representatives. A two-change 00 candidate is the indicator of a nonempty internal interval, called a window. These observations give doubled distance caps $d+1$ for one change, $d+2$ for two changes with endpoints 11, and $d+3$ for windows and three changes. The old bounds follow by copying the candidate bit. The new weight is at most $d+1$ since at least two extras are zeros.

## The rank-three estimate

Call a prefix aligned if each cut has mismatches on both sides. At distance $d+3=p+N$ a three-change prefix must mismatch all extras except one of the five selected. Its cuts are aligned since flipping an agreeing site adjoining a cut would improve the distance at rank at most three. In particular the copies have equal candidate bits. Deleting a copy gives an old three-change prefix at $d+2$ or $d+3$, injectively. This pays the extra unit of the three-change fee at $m\ge1$. Thus the net loss is at most the number of new three-change prefixes at $d+2$ or $d+3$.

At most $2\binom p3$ of these are aligned. In the orientation starting in one an aligned prefix has a left attached ones interval ending at zero-run $j$, then an internal ones interval from zero-run $l$ through zero-run $q$, where $1\le j<l\le q\le p-1$. These three indices determine all cuts. At $d+3$ the necessary ranges for these indices follow from the demanded bits on the five extras and the initial one and final zero.

| One agreement | Candidate on the five sites | $j$ | $l$ | $q$ | Width product |
|---|---|---|---|---|---|
| First | 11010 | $h,\ldots,v-1$ | $v,\ldots,k$ | $k,\ldots,g-1$ | $B_0CD$ |
| Second | 00010 | $1,\ldots,f-1$ | $v,\ldots,k$ | $k,\ldots,g-1$ | $FCD$ |
| Third | 01110 | $1,\ldots,f-1$ | $f,\ldots,h$ | $k,\ldots,g-1$ | $FAD$ |
| Fourth | 01000 | $1,\ldots,f-1$ | $f,\ldots,h$ | $h,\ldots,v-1$ | $FAB_0$ |
| Fifth | 01011 | impossible | | | |

Reversal exchanges $A,D$, $B_0,C$ and $F,H$. Every unaligned prefix at $d+2$ improves at an agreeing site beside a cut. If three changes remain, it comes by moving a cut one site from an aligned prefix at $d+3$. If a change disappears, the improved prefix is a window at $d+3$ obtained by removing the attached initial singleton one or its reflection. Rank one cannot attain this distance.

For any row of widths $a,b,c$ the usual shift bound is $3abc+ab+ac+bc$. For fixed other cuts the extremal legal positions of a cut prescribe identical candidate bits on every extra, so the intervening sites are all singleton runs. The positions lie in a step-two grid with at most the indicated width. Their one-site shifts therefore lie in a grid of width at most one greater.

The same bound covers disappearance of the attached singleton. In the last three possible rows, allow a virtual initial interval of length zero, with $j=0$, only when counting movements of the first cut. This is precisely a window at $d+3$ with the same agreement pattern on all extras. Its only move creating an initial ones interval is to put one at the first site. If there is also a legal positive $j$ for the same two remaining cuts, no extra can intervene between the virtual and first positive cuts. The latter is at position $2j$ since the initial runs are then singleton. All moves, including the virtual one, still lie in positions $1,3,\ldots,2F+1$. If only the virtual move exists the same bound holds, including $F=0$. Thus the count for the first cut stays at most $(F+1)bc$. The other two moves use only genuine positive $j$. Reversal treats the other endpoint.

The eight products and their pair products sum to
$$
 Z=z(AB_0+AD+CD)+xB_0C,\qquad
 Y=2(AB_0+AD+CD)+z(2x+y)+xy+2B_0C .
$$
The [same polynomial inequalities](lower-radius-combinatorics.md#uniform-bounds-on-the-sums) give $25Z\le S^3$, $4Y\le3S^2$, allowing $z=0$. Thus the net three-change loss is at most
$$
2\binom p3+3(p+1)^3/25+3(p+1)^2/4 . \tag{1}
$$

## The three types of optimal windows

An aligned window begins at the first site of a zero-run and ends at the last site of that run or a later zero-run. It scores $p+1$ on representatives. Write $U,W,V$ for the counts of aligned windows at $d+3,d+2,d+1$, agreeing with one, two and three extras respectively. Every window at these distances touches a zero, since the weight is at most $d+1$. Straightening both ends to the first and last touched zero-run edges gains one mismatch per moved site. Thus all windows at $d+3$ are aligned. At $d+2$ or $d+1$ unaligned windows arise from one or two endpoint movements.

An optimum agrees on exactly one selected extra and mismatches all others. Its index ranges are the last two columns of indices of the three rows above allowing $j=0$. Call these types $CD,AD,AB_0$ respectively, according as the agreement is on the first zero, middle one or last zero. For the type to exist the corresponding extra block must contain just one extra. For instance an optimum omitting the first zero must include every last-block zero while excluding all middle ones, so it cannot include any first-block zero. The other two assertions follow by reflection or by having to include both blocks of zeros. Conversely if that block has one extra, the aligned span of the required zero block or blocks realizes this optimum.

For each present type count the sum of its two widths and let $r$ be the sum over present types. Thus
$$
r\le (C+D)+(A+D)+(A+B_0)=r_0 .
$$
Let $r_i$ omit from this sum the types agreeing at the inserted extra. Within a type of widths $a,b$, there are at most $a+b$ trimmable window sides across all optima. A trimmable side must be at the very first or last required nonunit zero-run. Likewise there are at most $a+b$ sides allowing an outward extension by two sites. Such a side fixes the adjacent nonunit one-run nearest the required zero block on that side. An extension here must preserve the same first and last touched zero-runs. Write $D_1,D_2$ for the counts of all windows at $d+2,d+1$. In particular
$$
D_1\le W+2U+r . \tag{2}
$$

## Fixed and variable parts of the fee

Use $I=[m\ge1]$, $J=[m\ge2]$, $K=[m\ge3]$ and let $A_i$ be the number of optima agreeing at $i$. Let $D_{j,a}$ count the windows in $D_j$ agreeing at both copies, and $P$ count windows in $D_1$ splitting the copies. No optimum splits them. Contraction and copying are inverse on nonsplit windows. Thus the old counts at $d+3,d+2,d+1$ respectively are
$$
 A_i,\quad U-A_i+D_{1,a},\quad D_1-D_{1,a}-P+D_{2,a}.
$$

The grouped and constant rows cost $M P_g+Z_g$. Both terms vanish unless there are exactly two extra zeros. In that case $w'=d+1$ and $B'$ has $p+1$ zeros, so $P_g=p+1$, $Z_g=\binom{p+1}2$, except if $I=1$ and the marked extra is zero. In that exception the old grouped correction refunds $Mp+\binom p2$, leaving $P_g=1$, $Z_g=p$.

Substituting the preceding old counts into the [signed ledger](lower-radius.md) gives the combined cost of windows and grouped corrections
$$
 M Q_m+3U+2D_1-(I+2J)A_i-2I D_{1,a}+Z_g,\qquad
 Q_m=U+D_1+D_2+I(P-D_{2,a})-J D_{1,a}-K A_i+P_g . \tag{3}
$$
For clarity, $Q_3$ denotes the value with all three indicators equal to one. Then $Q_1=Q_3+A_i+D_{1,a}$ and $Q_2=Q_3+A_i$. Therefore
$$
 mQ_m-(I+2J)A_i-2I D_{1,a}\le m Q_3 . \tag{4}
$$
For $m=0$ this is equality and the change in $P_g$ at the first width causes no problem.

## Counting endpoint motions

We claim
$$
 Q_m\le4U+4W+V+4r+6-\eta,\qquad
 Q_3\le4S_i+4r_i+6, \tag{5}
$$
where $S_i$ counts all aligned windows mismatching $i$. One may use $\eta=0$ always. If all three types are present one may use $\eta=\min(r_0+1,x+5)$. In this last case at $p=3,N=5$ add two further units to $\eta$.

First ignore the grouped fee. Optima and their one-step motions cost at most $3U+r$. Two steps on opposite sides cost at most $U+r$ plus one per optimum with both ends trimmable, by multiplying the two bounds one plus the possible trim on each side. Two-site trims and two-site extensions each cost at most $r$. A window in $W$ contributes itself and at most three motions, with one additional motion allowed if both ends are trimmable. Across $U,W$ combined, the number with both ends trimmable is at most six. Such windows have both terminals at nonunit zero-runs, and can omit at most two nonunit zero-runs in all. The numbers omitted at left and right determine the terminals. This gives the first estimate before $P_g$, with $\eta=0$.

The split term at $I=1$ fits the same budgets. A split from trimming a marked zero uses a length-two run, so a two-site trim retaining the alignment is unavailable. A split extending into a marked one is paired with the two-site extension over both copies if legal. The latter lies in $D_{2,a}$ and is refunded. If illegal because the copies are at an exterior endpoint, that two-site extension slot is free for the split. These pairings are injective because the straightened optimum and moving side are recovered. They are counted within the respective $r$ bounds for trimmable sides and sides adjacent to a nonunit one-run.

For $Q_3$ omit all aligned windows agreeing at $i$ and their motions. If an aligned window agrees on a marked zero, every motion preserving the alignment still excludes that zero-run. If it agrees on a marked one, the marked one lies between touched zero-runs and stays inside. The removed contributions are exactly covered by $A_i,D_{1,a},D_{2,a}$. In the preceding split pairing the refunded two-site extension comes from a mismatching optimum and hence uses a different refunded window. The same motion proof now gives $4S_i+4r_i+6$ before the grouped coefficient.

When $P_g$ is present there are just two nonunit zero-runs, both of length two. Only three terminal pairs have both ends trimmable. The $p-3$ aligned singleton zero-runs in $W$ cost at most three each instead of four. If the mark is one or $m=0$, these savings are retained, and there are no two-site trims or charged split trims. Since $P_g=p+1$, this gives a total additive allowance of $3r+3+4$ beyond $4U+4W+V$. It is at most $4r+6$ since the types $AB_0,CD$ are both present. For $Q_3$ with a one mark both these types still mismatch the mark, so the same estimate holds with $r_i$. If the mark is zero and $m\ge1$, the split trims can use the trim budget, and $P_g=1$ fits with the three terminal pairs. This proves both ordinary bounds in (5).

If all three types are present, each zero block and the middle one block consists of a single extra. Every pair of nonunit zero-run terminals gives an optimum. In each of the two same-run windows, trimming both ends erases the interval. Consequently the additive allowance for double trims or extra motions is just one instead of three. For the case without charged split trims the preceding allowance improves to $3r_0+1+4$, saving $r_0+1$ from $4r_0+6$.

For a marked zero at $m\ge1$, count left and right single trims separately. Marking the first zero gives at most $B_0$ left trims and $A$ right trims in type $AB_0$, plus $D$ left trims in type $AD$. In particular the window consisting of the first nonunit zero-run permits two different single trims. Marking the last zero gives at most $D$ left trims and $C$ right trims in type $CD$, plus $A$ right trims in type $AD$. The respective totals $A+B_0+D$ and $A+C+D$ are both at most $s-1$. The allowance is therefore at most
$$
3r_0+1+(s-1)+1=3r_0+s+1,
$$
saving $x+5$ because $r_0=s+x$. Finally if $p=3,N=5$ all five runs have length two. At least one outer one-run is unmarked. The two optima adjacent to this unmarked endpoint can neither extend two sites into it nor charge a split there. This saves two further units.

## The triple budget

Write $S_j$ for the number of aligned windows mismatching extra $j$. This also counts the triples using that extra and two representatives, giving $l(p-l)$ on zero-run $l$ and $\binom l2+\binom{p-l+1}2$ on one-run $l$. Write $T'$ for all 101 triples, $\Delta$ for those through $i$, and $T_{23}$ for those with two or three extras. Then
$$
 T'=\binom{p+1}3+\sum_j S_j+T_{23},\qquad
 \sum_j S_j\ge(N-1)U+(N-2)W+(N-3)V .
$$
We need the bounds
$$
 T_{23}\ge3p+r_0+1+(N-5)(r+2),\qquad
 \Delta\ge S_i+r_i+2 . \tag{6}
$$

Among the five selected extras the six opposite-color pairs give $p+h+2p-k$ triples with an additional representative one. The three pairs of ones give $2(g-f)$ triples with an additional representative zero. The selected sites give four triples entirely among themselves. Their sum is $3p+r_0+1$.

For every further extra use just triples with one selected extra and a representative, or two selected extras. These sets are disjoint across further extras. The following lower bounds count such triples, and also hold through a selected extra of the same block using the other selected sites.
* For a first-block one at index $t\le f$ the count is at least $(p-h)+(p-k)+(v-t)+(g-t)+3\ge r_0+3$. At $t=f$ the difference of the first four terms from $r_0$ is $2B_0+C+D-4+2H\ge0$. The last block is reflected.
* For a middle one the count is at least $h+(p-k)+(g-f)+2=p+x+1\ge s+2$. The type $AD$ agrees at a selected middle one, or is absent if there is a further middle one. The applicable width sum is at most $s$.
* For a first-block zero at index $t\ge h$ the count is at least $p+t+2\ge s+A+1$. The type $CD$ agrees at a selected first-block zero, or is absent if there is a further such zero. The applicable width sum is at most $s+A-C$. The last zero block is reflected.

These bounds prove (6), using $r$ for a further extra and $r_i$ for the inserted site. In particular $Q_3\le4\Delta-2$.

## The sign

By (2) through (6), the cost in (3) is at most
$$
 4\sum_j S_j+4m\Delta-2m-U-2W+2r+(N-3)(4r+6-\eta)+\binom{p+1}2 .
$$
The rank-four middle-slab counts cannot decrease when the candidate bit is copied. All other cost rows vanish under the distance caps above. Subtract the last display and (1) from $4T'+4m\Delta$. With $S=p+1$ the gain is bounded below by
$$
 2m+P(p)+U+2W+12p+4r_0-10r+2N-18+(N-3)\eta,
$$
where
$$
 P(p)=2\binom p3+4\binom p2-\binom{p+1}2-3S^3/25-3S^2/4 .
$$
This polynomial exceeds $-12$ for all $p\ge3$. Its values at three and four are $-11.68,-11.75$, and its derivative is positive from four onward.

If a type is absent then $r\le r_0-2$ and $r_0\le2p$, so the terms after $P(p)$ sum to at least $2N+2\ge12$. Otherwise all three types are present and $U\ge3$. Those terms sum to at least
$$
3+6(2p-r_0)+2N-18+(N-3)\eta .
$$
Here $\eta\ge7$. If $N\ge6$ or $r_0<2p$, this is at least 12. It remains to treat $N=5$ and $r_0=2p$. Then $2z+y=2$ forces $z=0$, $B_0=C=1$ and $x=p-1$. At $p=3$ the two further savings give $\eta=9$, and at $p\ge5$ we have $\eta\ge9$. In either case the same sum is at least 13.

At $p=4$ we have $\eta=8$, $A+D=3$ and $AD=2$. There is exactly one extra per block. Every choice in each of the three optimum ranges therefore agrees on precisely its required single extra, and different types have different agreements. Hence $U=AB_0+AD+CD=5$. Retaining this value in place of three gives $5+10-18+2\cdot8=13$. This proves that the gain exceeds $2m$ in every case and is at least $2m+1$ by integrality.
