# All longer runs are zero-runs

[Theorem and case split](README.md) · [Counting formula](ledger.md) · [Padding proof](padding.md)

Use the [theorem’s hypotheses](README.md). The old core starts and ends with one, has $p$ one-runs and $E$ extra sites beyond one site per run. At cutoff four and radius $d=p+E-1$, duplicate a singleton zero. Suppose the new core has $r\ge6$ nonunit runs, all zeros. Put $N=E+1$ and append $M=N-1+m$ zeros to both cores, $m\ge0$. Then the grouping gap increases by at least **73**. This is a written proof. [Lean](../../WangSorting/Ordered/OrderedZerosBudget.lean) verifies the arithmetic from the counting estimates. [The height transfer](padding.md) reduces to $m=0,1,2,3$ as the old height is at most $d+3$ by the change bound.

## Geometry

Label the zero-runs $1,\ldots,p-1$. Let the nonunit zero-run indices be $f=f_1<\cdots<f_r=g$ and put $u_j=f_{j+1}-f_j$. Take $a=f$, $b=p-g$, $s=a+b$, $q=g-f-5$. Reverse if needed to have $1\le a\le b$. Thus $q\ge0$ and $p=s+5+q$. Define

$$
D=\binom p2,\qquad J=\sum_j\binom{u_j+1}2,\qquad A=\sum_j\binom{u_j-1}2.
$$

We have $J-A=2(g-f)-(r-1)\le2q+5$ and $A\le\binom q2$ since the $u_j-1$ sum to at most $q$.

An aligned candidate has ones from the first site of zero-run $j$ to the last of zero-run $v$, $j\le v$, and zeros elsewhere. It scores $d+3$ mismatches minus the number of extra zeros it omits. Let $U,W,V$ count these alignments omitting zero, one, two extras respectively. We have $U=ab$. To omit just one extra requires omitting just the first or last nonunit run. Therefore $W\le b u_1 + a u_{r-1}\le s+bq$.

For each extra $z$ at zero index $j$, $S_z=j(p-j)$ counts aligned windows including it. Set $S=\sum_z S_z$. The new triple count is $T'=\binom{p+1}3+S$, and the increase $\Delta=S_i$ at the inserted extra $i$. Furthermore,

$$
 S\ge NU+(N-1)W+(N-2)V+N+22+6(s-2).
$$

Indeed alignments covering just one, two or three consecutive nonunit runs and starting and ending on those runs miss at least three extras. Their incidence contribution is at least $N+2(r-1)+3(r-2)$. In each of the three lengths, windows beginning at the first nonunit run can also start at any earlier index, and those ending at the last can end later. These distinct choices add at least $(1+2+3)(a+b-2)$.

## Window cost

Let $D_1,D_2$ be all new zero-ended two-change counts at $d+2,d+1$, and $B_0,B_1$ their old counterparts. The old one-change credit vanishes. The new one-change count at $d+2$ is $s$, since an attached interval must cover every nonunit zero and stop exactly at a zero-run boundary. Its free end has $b$ choices from the left and $a$ from the right. Both weights are at most $d$. Put $I=[m\ge1]$, $K=[m\ge2]$. The [shell formula](../../WangSorting/Ordered/ExtraBlockLedger.lean) gives net window cost, after the one-change credit, at most
$$
 C=(N-1+m)Q+2D_1+3U,\qquad
 Q=U+D_1+D_2+I(U+D_1-B_0-B_1)+K(U-B_0)-s .
$$
Indeed $B_0\ge U$ by contraction, so the additional $2I(U-B_0)$ may be discarded.

For an optimum $[j,v]$, $1\le j\le f$ and $g\le v\le p-1$. Its one-step left motions preserving alignment number at most $1+[j=f]-[j=1]$. The first one-run is a singleton, so extending into it would touch the endpoint. The right bound is $1+[v=g]-[v=p-1]$. The two sums over their respective indices are $a$ and $b$. Thus $D_1\le W+2U$, and simultaneous one-step motions at both ends have total count at most $U$. Two steps on one side can only trim a terminal nonunit zero-run, with at most $s$ choices overall.

As in the [marked refund argument](ordered-middle.md), for $m\ge1$ nonsplit windows in $U,D_1$ contract injectively to the old counts $B_0,B_1$. Splits in $D_1$ use one-site trims of the marked length-two run, and each such trim rules out a two-site trim on the same side. The $s$ choices above therefore include the split cost. Let $W_i,V_i$ count aligned members omitting the inserted site. Their $D_2$ contributions, including the one-step motions of $W_i$, agree on both copies and refund against distinct unused old windows at $d+1$. Indeed a moved endpoint cannot enter a different zero-run in one step. Also $B_0\ge U+W_i$. Thus at $m\ge2$ the second refund removes $W_i$ itself. All remaining runners-up contribute at most four choices each including their aligned form, apart from at most two extra choices when both terminal zero-runs are nonunit. Such a runner-up must omit just the first or last nonunit zero-run. The term $-s$ pays the entire two-step trim budget. We obtain

$$
Q\le4U+4W+V+2,\qquad
Q\le4U+4(W-W_i)+(V-V_i)+2+[m=1]W_i\quad(m\ge1).
$$

Since $\Delta\ge U+W-W_i+V-V_i$ and $m\le3$, $mQ\le4m\Delta+W+6$. Substitution gives
$$
 C\le4S+4m\Delta+3U+3W-96-24(s-2).
$$

## Three cuts and four cuts

For orientation starting in one, write $j$ for the zero index ending the attached interval and $v,w$ for the zero indices beginning and ending the internal interval. Aligned candidates have $j<v\le w$ and the total for both orientations is $2\binom p3$. At distance $d+3$ all extras must be covered. For $j<f$, summing choices of $v$ from $j+1$ to $f$ gives $b\binom a2$ candidates. For $j\ge g$ there are $\binom{b+1}3$. For $f_i\le j<f_{i+1}$, the choices $j<v\le f_{i+1}$ contribute $b\binom{u_i+1}2$ in total. Adding the reflection gives
$$
 Z=\binom{s+1}3-U+sJ .
$$

Every unaligned three-change candidate at $d+2$ improves by flipping an agreeing site at a cut. If that removes a change the result is a two-change optimum, with at most $2U$ reverse moves at the endpoints. A prefix with two changes and both ends one cannot score $d+3$ since on alternating representatives it gains at most one over the constant one candidate. A one-change candidate cannot score $d+3$ either.

If the improvement preserves three changes, fix two of the three aligned indices. The remaining optimal choices form a consecutive range. For $j$ the lower bound is the last nonunit index strictly before $v$ if present, and the upper bound is $v-1$. For $v$ start at $j+1$ and stop at the next nonunit after $j$ or at $w$, whichever comes first. For $w$ start at $\max(v,g)$ and stop at $p-1$. Empty or otherwise invalid fibers contribute nothing. Successive physical positions within any range are two sites apart because the intervening one and zero are singletons. Thus each fiber of size $t$ supplies at most $t+1$ distinct one-step moves. There are at most $D$ nonempty fibers per coordinate and orientation. The total unaligned count at $d+2$ is at most $3Z+6D+2U$. Allowing two charges for a maximizer and discarding the old refund gives three-change cost
$$
 R\le 2\binom p3+4Z+6D+2U .
$$

To lower-bound the gain $F$ in the four-change slab, preserve every old candidate by copying its marked bit. For extra candidates select four distinct zero indices in order in one of the following ways.

- Three strictly before $f$, and one at or after $g$.
- One at or before $f$, and three strictly after $g$.
- One at or before $f$, two strictly between consecutive nonunit zero indices, and one at or after $g$.

Use the first zero at $f$ and the last zero at $g$ when selected. The other selected zeros are singletons. Place each of four cuts immediately before or after its selected site and start the candidate at zero. Pick three of the four cuts to exclude their selected site and the other to include it. These cuts are always distinct. Each enclosed interval, with both selected sites included, would have surplus one on the representatives. Choose the specified sites at $f,g$ as representatives. All extras lie in the two intervals and excluding three selected sites gives total surplus $N-1$, hence distance $d+1$. The candidate mismatches both copies or splits them, even if the mark is at $f$ or $g$. In the first case its contraction has distance $d$ outside the old slab, and in the second case it cannot be an image. Each cut determines its selected zero uniquely because distinct selected zero indices use disjoint slots. Therefore
$$
 F\ge 4\left[b\binom{a-1}3+a\binom{b-1}3+UA\right].
$$

## Arithmetic

The gain is at least $4T'+4m\Delta-C-R+F$. Use $U\ge s-1$ to bound $4UA-4sJ\ge-4s(2q+5)-2q(q-1)$. Substituting the other estimates makes the bound smallest at $q=0$, since the increase multiplied by three is
$$
 q(3s^2-6s+26-9b)+3(s+1)q^2+q^3\ge0.
$$
At $q=0$, three times the remaining bound is
$$
 -s^3+9s^2+13s+144+U(2s^2-12s+41-4U).
$$
This is concave in $U$ on $[s-1,s^2/4]$ and at least 219 at both ends for $s\ge2$. For the first endpoint, the excess over 219 factors as $(s-2)(s^2-7s+60)$. For the second, four times that excess is $s^2(s-8)^2+13s^2+52s-300$, which is positive for $s\ge4$. At $s=2,3$ direct substitution gives nonnegative values. This proves the margin. See also [the arithmetic proof](../../WangSorting/Ordered/OrderedZerosBudget.lean).
