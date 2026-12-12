# Five or more alternating blocks of extra sites

[Theorem and case split](README.md) · [Counting formula](ledger.md) · [Padding proof](padding.md)

Let $B$ start and end in one and have $p\ge3$ one-runs. Write $E=|B|-(2p-1)$ and $d=p+E-1$. Duplicate a marked singleton core run to obtain $B'$. Append $M\ge1$ zeros to each core and require $2d<|B|+M$. Let $G$ denote the ordinary ball count about the center with its ones grouped, minus that about the given center, at radius $d$ and cutoff four.

Read the colors of the runs of length at least two in **the doubled core**, omitting all singleton runs. Suppose this list contains five alternating colors as a subsequence, either 10101 or 01010. There are no further restrictions on their lengths or spacing. Set $N=E+1$. Then

$$
G(B'0^M)-G(B0^M)\ \ge\ 5N-17\ \ge\ 8 .
$$

The proof uses the [counting formula](ledger.md) and the [padding argument](padding.md). The hypothesis is automatic if the **old** list already has five alternating colors, since inserting the color of the marked run into that list preserves the subsequence. The [next case](four-block-runs.md) treats exactly four blocks.

## Prefix bounds and the loss to pay

Reserve one representative site of each core run. The other sites are called extras. Their word in $B'$ has $N$ letters, including the inserted site $i$, and at least two of each color. The representatives alternate, starting and ending in one. A candidate with at most $r$ changes, restricted to them, scores at most $p+2,p+1,p$ mismatches for $r=4,3,1$ respectively. Each of its at most $r+1$ constant pieces has at most one more mismatch than agreement, and the total length is odd. Thus the old height is at most $p+2+E=d+3$. Write $M=N-1+m$, $m\ge0$. By the padding argument it suffices to consider $0\le m\le3$.

On $B'$ no candidate with at most three changes can attain $p+1+N=d+3$. It would have to mismatch all extras, requiring four changes on those five alternating sites alone. Hence these candidates have at most $d+2$ mismatches. Also the new and old weights are at most $d=p+N-2$ because there are at least two extra zeros in $B'$. Consequently there is no grouped endpoint correction. The old one-change count at distance $d+2$ vanishes since $p+E=d+1$.

Let $T'$ count 101 subsequences in $B'$ and $\Delta$ count those using the inserted site. Write $A'$ for the best distance to an indicator of a nonempty strictly internal interval of ones in $B'$. Let $U,V$ count these windows at $d+2,d+1$ respectively, and put $Q=U+V$. Let $R$ count three-change prefixes at $d+2$ in $B'$. The four-change middle-slab term cannot decrease. Indeed, copying the candidate bit at the mark keeps the rank and endpoints and increases its distance by either zero or one as the upper edge of the slab increases by one.

In the signed ledger the triple contribution to the gain is $4T'+4m\Delta$. The three-change cost is at most $R$. Since each such prefix is maximal among prefixes with at most three changes, each cut has mismatch on both sides. Otherwise flipping an agreeing site next to the cut improves its distance without increasing the number of changes. In the orientation starting in one, the first ones interval touches the left end. Its last zero-run in the core, and the first and last zero-runs of the second ones interval, have indices $1\le j<k\le u\le p-1$ determining all cuts. The opposite orientation is counted by reflection. Thus $R\le 2\binom p3$.

The new two-change cost is $MQ+2U+[m\ge1]MU$. For $m\ge1$ the old gap refunds at least $M$ for every old window at either $d+1$ or $d+2$. An optimal new window has both cuts aligned to whole zero runs, by the same improvement argument. It never splits the copies, so contraction gives distinct old windows, preserving nonemptiness and interiority. In particular each of the $U$ windows contracts to distance $d+1$ or $d+2$. Thus the net cost $C$ satisfies

$$
C\le MQ+2U .
$$

The ledger now gives a lower bound $4T'+4m\Delta-R-C$ on the gain. All subsequent counts concern the doubled core.

## An interval budget for every extra

Index one-runs $1,\ldots,p$ and zero-runs $1,\ldots,p-1$ from left to right. An aligned window goes from the first zero in zero-run $j$ through the last in zero-run $k$, for $j\le k$. There are $D=\binom p2$ choices. Each scores $p+1$ mismatches on representatives, hence has distance $d+3$ minus its number of agreeing extras. For each extra $t$, let $S_t$ count the aligned windows mismatching it. Directly,

$$
S_t=j(p-j)\quad\text{on zero-run }j,\qquad
S_t=\binom a2+\binom{p-a+1}2\quad\text{on one-run }a .
$$

This is also the number of 101 triples containing $t$ and two representatives. Put $T_0=\binom{p+1}3$, the number of triples using only representatives. If $T_2$ counts triples with exactly two extras, then

$$
T'\ge T_0+\sum_t S_t+T_2,\qquad
T_2\ge n_0 n_1\ge 2(N-2),\qquad \Delta\ge S_i+2 ,
$$

where $n_0,n_1$ count extra zeros and ones. Each pair of opposite-color extras can be completed by a representative one on the far side of the zero. Distinct pairs give distinct triples, and the inserted extra has at least two choices of opposite-color extra.

If $A'\le d+1$, all $Q$ counted windows are aligned maxima, each agreeing on exactly two extras. Hence $NQ\le\sum_t S_t+2Q$. At $m\ge1$ the counted windows agreeing at $i$ contract to old windows at $d+1$, refunding at least $M$ each. The others are at most $S_i$. Thus

$$
C\le (N-1)Q+mS_i\le \sum_t S_t+D+m\Delta.
$$

Since $4T_0-2\binom p3=2\binom p3+4D$, this gives at least the claimed bound.

## One step below the best aligned windows

Suppose $A'=d+2$. Let $W$ count aligned windows at $d+1$. Then $U+W\le D$, and each of $U,W$ agrees on exactly one, respectively two, extras. Every window at $d+1$ touches a zero since the core weight is at most $d$. Straighten its endpoints to the outer edges of its first and last touched zero-runs. Each site moved gains one mismatch. Thus every unaligned window counted in $V$ arises from one of $U$ by one step. There are at most two outward extensions and one trim for each terminal zero-run of length at least two. To keep the same straightened window a trim must still touch that zero-run.

Let $B_2$ count the optima with both terminal zero-runs nonunit, allowing the two runs to coincide. Such an optimum can omit at most one extra zero. Its terminals are therefore the first and last nonunit zero-runs, or these endpoints with just the first or just the last such run omitted. Hence $B_2\le3$. Each optimum with at most one trim supplies at most four windows including itself, so

$$
Q\le4U+W+B_2 .
$$

Write $U_t,W_t$ for the respective aligned windows agreeing at $t$. Since $S_t\ge U-U_t+W-W_t$,

$$
Q\le4S_t+4U_t+W_t+B_2 .
$$

Summing over the $N$ extras yields

$$
NQ\le4\sum_t S_t+4U+2W+3N
\le4(T'-T_0)+4U+2W-(5N-16).
$$

## Windows agreeing at the inserted site

An optimum agreeing at $i$ has already used up its one allowed agreement on extras. Every other extra must mismatch. Fix a zero extra distinct from $i$, which exists since there are at least two extra zeros. All $U_i$ optima must include its zero-run, say $j$, giving

$$
U_i\le j(p-j)\le q=\lfloor p^2/4\rfloor .
$$

This holds whether the omitted extra is a zero or a one, and does not assume a particular position in the extra word. Substituting $t=i$ in the previous window estimate and using $B_2\le3$ and $\Delta\ge S_i+2$ gives

$$
Q\le4\Delta+4U_i+W-5.
$$

For $m\ge1$ the $U_i$ optima contract to distinct old windows at distance $d+2$, since an agreement is deleted. The earlier calculation credited only $M$ per such old window. Its actual refund is $M+2+[m\ge2]M$, so we can strengthen the cost bound to

$$
 C\le MQ+2U-b_m U_i,\qquad b_m=2[m\ge1]+M[m\ge2].
$$

Consequently $mQ-b_m U_i\le4m\Delta+3W+L$ where $L=\max(0,2q-5,3q-15)$. Indeed the four upper estimates for $(4m-b_m)U_i-5m$, using $M=N-1+m$ and $N\ge5$, are $0,2q-5,-10,3q-15$ in order.

## Summing the costs

Using $Q\ge U+W$ gives

$$
\begin{aligned}
C&\le NQ-Q+mQ+2U-b_m U_i\\
 &\le4(T'-T_0)+4m\Delta+5U+4W-(5N-16)+L\\
 &\le4(T'-T_0)+4m\Delta+5D-(5N-16)+L.
\end{aligned}
$$

Subtracting this cost and the three-change bound leaves at least $2\binom p3-D+5N-16-L$. Now $2\binom p3-D=p(p-1)(2p-7)/6$. At $p=3,4,5$ its values are $-1,2,10$, whereas $L$ takes values $0,3,7$. For $p\ge6$ the expression is at least $5p(p-1)/6$, which dominates both $p^2/2-5$ and $3p^2/4-15$. This proves the margin $5N-17$. The padding argument preserves that same margin for arbitrary proper padding.

## Connection to the arithmetic proof

The [Lean argument](../../WangSorting/Ordered/ExtraBlockBudget.lean) uses a slightly sharper incidence count common to this case and the next two. Write $S=\sum_t S_t$. Then $S\ge(N-1)U+(N-2)W$, so $Q\le4U+W+3$ gives

$$
NQ\le4S+4U+(8-3N)W+3N.
$$

When $U=0$, put $W=Q$. The same inequalities hold, and $Q\le4\Delta+4U_i+W-5$ follows from $\Delta\ge2$. Thus the arithmetic hypotheses also cover the case in which no window reaches $d+2$.
