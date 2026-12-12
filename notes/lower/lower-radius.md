# A uniform gain one radius lower

A special case of the [all-orders proof](README.md) for [Wang's Remark 4](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint). This concerns the grouped center of the same weight. For a center $y$, let $G(y,d)$ be its grouped ball count minus its own ball count. Both counts are over ordinary binary words of length $|y|$ with at most four linear changes and distance at most $d$.

## Result

Take an old core $B$ beginning and ending with one and having $p\ge3$ runs of ones. Write $E=|B|-(2p-1)$ and **$d=p+E-2$**. Double any singleton run in the core to give $B'$. Append $M\ge1$ zero sites to both, where $2d<|B|+M$. From $B'$ delete one representative of each run, retaining all other sites in order. If that extra word contains **01010 as a subsequence**, then the written argument below gives

$$
G(B'0^M,d)-G(B0^M,d)\ \ge\ 2M+7.
$$

There is no upper bound on the length, number of runs or padding. Either color may be copied. The five selected extras may include the new copy. Equivalently one may look for five longer runs of the specified colors in order in the doubled core, skipping runs as needed. The condition holds whenever the old maximum distance $H$ from a prefix with at most four changes is at most $d+3$. It also permits some cases with $H=d+4$. See [the height proof](lower-radius-combinatorics.md#when-five-extras-can-be-selected).

This is a **written partial theorem**. The [Lean bridge](../../WangSorting/Lower/LowerRadiusBridge.lean) proves the stated margin for ordinary counts conditional on explicit distance and counting estimates. The geometric arguments giving those estimates have not been formalized. The [case split](README.md) addresses the other color orders at this radius.

## How the fees change

The [earlier all-run argument](../ordered/README.md) used radius $p+E-1$. To compare the same core and its double at the smaller radius, put $N=E+1$ and $m=|B|+M-2d-1=M-(N-3)$. The two middle widths are $m$ and $m+1$. The following ledger applies even without the five-extra hypothesis.

For either core separately write $w,z$ for its ones and zeros, $T$ for the number of subsequences 101, and $m_*$ for its width. Start its gap at $4m_*T$. For each height $h=d+j$, $1\le j\le m_*$, take every candidate prefix of the same length as the core. Let $t$ be its distance from the core minus $h$. For $t<0$ add zero. Otherwise add the table entry. A dash indicates an impossible offset. A four-change row is zero at every positive offset, including offset four. Higher ranks give zero. Subtract the grouped fee at the same height.

| Rank and endpoint bits | $t=0$ | $t=1$ | $t=2$ | $t=3$ |
|---|---:|---:|---:|---:|
| 0, all zeros | $\binom M2$ | $M(M+2)$ | $c_2(M)$ | — |
| 0, all ones | 0 | 0 | — | — |
| 1, either | 0 | $M$ | $2M+3$ | — |
| 2, 00 | $-M$ | $-(M+2)$ | $-(M+3)$ | $-(M+4)$ |
| 2, 11 | 0 | 0 | $1$ | — |
| 3, either | 0 | $-1$ | $-1$ | $-1$ |
| 4, 00 | $1$ | 0 | 0 | 0 |
| 4, 11 | 0 | 0 | 0 | 0 |

Here $c_2(M)=(M+3)(3M+4)/2$. On one site per run, the alternating word admits at most $p,p+1,p+2$ mismatches at ranks at most one, three and four respectively. Indeed each constant piece has surplus at most one and the total length is odd. The rank-two 11 orientation scores at most $p$ since it reverses a single interval of the all-one candidate. Add at most $N$ more mismatches, or $N-1$ before doubling. Also $w\le p+N=d+3$ and $z\le p-1+N=d+2$. These bounds justify the dashes. Compared with the previous radius the constant-zero and one-change rows acquire offset two, both negative rows acquire offset three, and the positive 11 row at offset two can now occur.

For the grouped word shorten the prefix to $1^w$ and put $P=M+z$. Its correction is zero if $q=w-h<0$. Otherwise it equals

$$
g_0=\binom P2,\qquad
g_1=P(P+4-w),\qquad
g_2=c_2(P)+2P-(P+2)(w-2)-P(w-3)+\binom{w-3}2.
$$

Indeed a candidate on this prefix has at most $q$ ones to be relevant. For $q=1$ the internal singleton contributes $-P$ at each of $w-2$ positions. For $q=2$ the two attached singletons contribute $2P$, internal singletons cost $P+2$ each, adjacent internal pairs cost $P$ each and separated internal pairs earn one each. All other choices give zero. The all-zero candidate supplies the first term in each case.

[LowerRadiusLedger.signed_gap](../../WangSorting/Lower/LowerRadiusLedger.lean) proves the formula using twice the fees, summed over literal candidate prefixes for both centers. It works at every proper radius, for any positive-weight binary core and nonempty zero padding. It uses the public ordinary shell partition and grouped polynomial identity. The simplification of the grouped prefix to the three displayed closed forms is written arithmetic.

## Reduction under the five-extra hypothesis

Choose one representative per run, retaining the old marked bit, and choose five extras in order in $B'$ of colors 01010. In particular $p\ge4$, $N\ge5$ and both bit counts of $B'$ are at most $d=p+N-3$. Any one-change candidate scores at most $p$ on the representatives and misses at least two of the five opportunities for mismatch. It therefore scores at most $d+1$. A two-change 00 candidate scores at most $p+1$ on the representatives and misses at least two on the five extras. For endpoints 11 it scores at most $p$ on the representatives and misses at least one. A three-change candidate misses at least one on the extras and scores at most $p+1$ on the representatives. Thus every candidate of rank $r\le3$ scores at most $d+r$. The old cap follows by copying the candidate bit, which preserves rank and cannot decrease its score.

Write $X_j,R_j$ for numbers of old rank-two 00 and rank-three prefixes respectively at distance $d+j$. Use primes for the new counts. Let $U=X'_2$, $Q=X'_1+U$, $\Delta=T'-T$, $I=[m\ge1]$, $J=[m\ge2]$. The exact net costs for ranks two and three are

$$
C=M\bigl(Q+I(U-X_1-X_2)-JX_2\bigr)+2(U-IX_2),
\qquad
R=R'_2+(1+I)R'_3-IR_2-(I+J)R_3 .
$$

Every other low-rank or grouped correction vanishes. Copying injects the old four-change 00 prefixes strictly between distances $d$ and $n-d$ into the corresponding new set since the upper threshold increases by one. Dropping the nonnegative difference yields

$$
G(B'0^M,d)-G(B0^M,d)\ge 4T'+4m\Delta-C-R.
$$

[LowerRadiusBridge.gain](../../WangSorting/Lower/LowerRadiusBridge.lean) proves this directly under the rank and weight caps. The [three-cut proof](lower-radius-combinatorics.md) gives $R'_3\le R_2+R_3$ by contraction, including when the mark agrees, and
$$
R\le R'_2+R'_3\le 2\binom p3+3Z+Y,\qquad
25Z\le(p+2)^3,\quad4Y\le3(p+2)^2-8.
$$
Here $Z,Y$ are the integer sums of box products and face products denoted by $Z,\Sigma$ there.

## Paying for every padding length directly

A rank-two 00 candidate is the indicator of an internal interval. An aligned interval starts at the first site of a zero-run and ends at the last site of the same or a later zero-run. It scores $p+1$ on the representatives. Every window of score at least $d+1$ touches a zero, since the zero candidate scores at most $d$. Straighten its ends to the extremities of the first and last zero-runs touched. This changes only agreements to mismatches, increasing the score by exactly the number of changed sites. All $U$ are aligned. Write $W$ for the aligned count of score $d+1$, $A$ and $W_i$ for the aligned subsets of $U$ and $W$ agreeing at the inserted site $i$.

An unaligned window counted in $Q$ is one move from a member of $U$. It may extend by one on either side or trim one site while retaining the touched zero-run. There are at most three such moves unless both terminal zero-runs have length at least two. In that event the interval omits at most two nonunit zero-runs, since the score $d+2=p+1+N-2$ permits only two extra agreements. The numbers omitted on the left and right determine both terminal runs. There are at most six ordered pairs of nonnegative integers summing to at most two. This argument counts possibilities from above and never requires simultaneous trims. Consequently

$$
Q\le4U+W+6.
$$

For an extra $x$ let $S_x$ count aligned intervals mismatching it, and put $S=\sum_x S_x$. Incidences give $S\ge(N-2)U+(N-3)W$. For a zero in the $j$th zero-run, $S_x=j(p-j)$. For a one in the $j$th one-run, $S_x=\binom j2+\binom{p-j+1}2$. These count exactly the 101 triples through $x$ with the other two sites representatives. At least two selected extras have color opposite to the inserted bit. Each such pair can be completed by a representative one on the far side of its zero. Thus $\Delta\ge S_i+2\ge U-A+W-W_i+2$.

Contraction of aligned optima is injective, since each optimum takes a constant value on the two copies. Therefore $U\le X_1+X_2$ and $A\le X_2$. In fact if $B_1$ counts lower windows at $d+1$ agreeing on both copies, then $X_2=A$ and $X_1=U-A+B_1$. An old optimum cannot mismatch the mark since duplicating it would exceed $d+2$. Every old window at $d+1$ either becomes a mismatching optimum or remains a lower window agreeing on both copies. Deletion is the inverse in all three classes. A stronger estimate pays the entire coefficient of $M$ once $m\ge2$.

$$
Q+U-X_1-2X_2\le 4(U-A)+(W-W_i)+6\le4\Delta-2 .
$$

To see the first inequality, give every new optimum two units and every other counted window one unit. Each old window of score $d+j$ has $j$ units and can be used only by its own duplication. An optimum agreeing with the copies costs nothing after contraction. One mismatching them costs one remaining unit. A lower window agreeing with both copies costs nothing. A remaining lower window either splits the pair or mismatches both. If it splits, straightening necessarily makes both sites mismatches, because it changes only agreements and becomes constant on that run. A nonsplit mismatch also stays a mismatch. Hence there are at most $W-W_i$ aligned lower windows left and $3(U-A)+6$ unaligned ones. Adding the unpaid optima proves the estimate.

The six cannot simply be suppressed. For $B=1001011001101001$, duplicating the first bit and using $d=9$ gives $U=8,A=0,W=6,W_i=0,Q=40,X_1=8,X_2=0$. The coefficient is 40, exceeding the proposed bound without the six by two. This is a failure of that intermediate estimate only.

For $m=0$ the cost is $(N-3)Q+2U$. For $m=1$ add at most $Q-2A$, since $X_1+X_2\ge U$ and $X_2\ge A$. For $m\ge2$ use both the coefficient estimate and $Q+U-X_1-2X_2\le Q$. Combining these with
$$
(N-3)Q\le4S-4U+(9-3N)W+6(N-3),\qquad Q\le4\Delta+4A+W-2
$$
gives $C\le4S+6(N-3)+m(4\Delta-2)$ at every width. This proof needs no asymptotic slope hypothesis or finite padding check.

## Triple count and conclusion

Representative-only triples number $\binom{p+1}3$, and triples having exactly one extra number $S$. Number zero-runs after the corresponding one-run. The selected extras have run indices $f,h,v,k,g$ with $1\le f<h\le v<k\le g<p$. Completing each opposite-color selected pair with a representative one gives $2f+p+2(p-g)$ triples. The two selected ones have $k-h$ representative zeros between them. The middle three selected extras form another 101. This gives at least $p+6$ further triples, with at least two more per unselected extra by pairing with selected sites of opposite color and using a representative one. Different families have distinct sets of extras. Within each fixed pair, choices of representative distinguish the triples. Thus
$$
T'\ge\binom{p+1}3+S+p+2N-4.
$$

Substitution shows that three times the gain minus $6m$ is at least
$$
p(p-1)(p+1)+3p(p-1)+12p+6N+6-9Z-3Y .
$$
For $p=4,5$ the integral bounds on $(Z,Y)$ give $(8,25),(13,34)$ respectively as upper bounds. For $p\ge6$ substitution of the polynomial bounds gives at least $6N+3$ by expansion in $p-6$. Hence the gain is at least $2N+1+2m=2M+7$.
