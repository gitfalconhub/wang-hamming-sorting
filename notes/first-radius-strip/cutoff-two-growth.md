# Inserting a bit at cutoff two

Write $V_k(y,r)$ for the number of binary words at ordinary Hamming distance at most $r$ from $y$ with at most $k$ differences between linearly consecutive positions. Set $V_k(y,r)=0$ for $r<0$, and let $D_k(y,r)=V_k(y^*,r)-V_k(y,r)$, where $y^*$ groups the ones before the zeros. The circular form of an even cutoff is equivalent to the linear definition.

**Theorem.** For every nonempty binary word $B$, every bit $c$, and every integer $s\ge0$ with $2s<|B|$,
$$
D_2(cB,s)\ \ge\ D_2(B,s).
$$
The theorem allows arbitrary endpoint bits in $B$. An empty $B$ has no proper nonnegative radius. Negative radii give identical zero gaps. Complementation and rotation give the same result for insertion of either bit at any cyclic gap.

## Insertion and walk counts

Complement bits so that $c=1$. Let $w,z$ count the ones and zeros of $B$. Use $B^*=1^w0^z$, which is rooted so that $1B^*$ is also sorted. Let $H(B,s)$ count candidates $x$ with two linear changes, both endpoints zero, and Hamming distance exactly $s$ from $B$. Insertion gives
$$
V_2(1B,s)-V_2(B,s)=V_1(B,s-1)-H(B,s).
$$
Indeed prepending 1 keeps each old admissible candidate except those with both endpoints zero and exactly two changes. Prepending 0 adds a mismatch and permits all candidates with at most one change and the same exceptional two-change family. The two cumulative terms for that family cancel except at distance $s$.

Write $P_0=0$ and let the steps of $P$ be $+1$ for zeros and $-1$ for ones, so $P_n=b=z-w$. Each nonconstant candidate with at most one change is a prefix or suffix of ones, and
$$
V_1(B,s-1)=\mathbf1_{w<s}+\mathbf1_{z<s}
+\#\{i: P_i<s-w\}+\#\{i:P_i>z-s\}.
$$
The indices in these two counts are internal, $1\le i<n$. The exceptional candidates are intervals of ones omitting both endpoints, so $H(B,s)$ counts the internal pairs $i<j$ such that $P_j-P_i=s-w$.

It suffices to prove that $H(B,s)-V_1(B,s-1)$ is minimized by the sorted walk, which takes all negative steps first. At $s=0$, a matching insertion can only preserve or increase the number of circular changes in the center, since replacing a seam by two edges cannot decrease the change count. The sorted volumes at radius zero both equal one. We now take $s\ge1$.

## Both counts at least the radius

Suppose $w>s$ and $z\ge s$. Put $q=w-s>0$. Here $H$ counts ordered internal pairs decreasing by $q$. For each internal vertex $j$ with $P_j<-q$, use an earlier internal $i$ with $P_i=P_j+q<0$. The path from $0$ to $P_j$ crosses that level. For each internal vertex $i$ with $P_i>z-s=b+q$, use a later internal $j$ with $P_j=P_i-q>b$. The path from $P_i$ to $b$ crosses that level. The pairs within each family are distinct due to their marked endpoint. The families are disjoint because their first levels respectively satisfy $P_i<0$ and $P_i>z-s\ge0$. Hence $H\ge V_1$.

For the sorted walk $H=V_1=2s-1$. The only visits counted by $V_1$ are levels $-q-1,\ldots,-w$, each visited twice except the bottom. A pair counted by $H$ starts on the descending part at one of the first $s$ internal vertices. It has two possible ends except for the last start, whose end is the bottom. The maximum possible ending level is $-q-1<b$, even when $z=s$.

Suppose $w=s<z$. Now $H=\sum_\ell \binom{m_\ell}{2}$, where $m_\ell$ counts internal visits to level $\ell$. The term $V_1$ counts visits outside $[0,b]$. For each visited outside level its contribution to $V_1-H$ is at most one, since $m-\binom m2\le1$ for every integer $m\ge1$. Each visited negative level $\ell$ requires a distinct down-step $\ell+1\to\ell$. Each visited level $\ell>b$ requires a distinct down-step $\ell\to\ell-1$ before reaching the final height $b$. The two step sets are disjoint, so there are at most $w$ such levels. The sorted walk has $V_1=2w-1$ and $H=w-1$, attaining the maximum $w$ for $V_1-H$.

## A walk inequality for the imbalanced cases

Consider any unit-step walk $T$ from $0$ to $a>2h$, where $h\ge1$. For any integer $1\le k\le a-h$, let $J_k(T)$ count internal pairs of vertices increasing by $k$. Mark internal vertices below $h$ or above $a-h$, and write $M_h(T)$ for their number. Then $J_k(T)-M_h(T)$ is at least the same difference for the monotone walk $0,1,\ldots,a$.

To prove this, repeatedly erase an adjacent pair of opposite steps, which exists while the walk has a down-step. Reverse the erasures. Each reinsertion introduces two internal vertices with adjacent levels, preserving the order and height of all previous internal vertices. At an initial erasure keep the first copy of the repeated height to preserve the initial endpoint. At a terminal erasure keep its last copy to preserve the terminal endpoint. An erasure cannot touch both endpoints since $a>0$. At an interior erasure either copy may be kept.

For each newly inserted low vertex $v<h$, use that vertex as the start of a pair with a later internal vertex of height $v+k<a$. For each newly inserted high vertex $v>a-h$, use that vertex as the end of a pair beginning at an earlier internal vertex of height $v-k>0$. The endpoint bounds ensure that the required crossing occurs internally. Both choices produce new pairs. A collision between a low and a high vertex's pairs would require the two new vertices to have one low and one high level, impossible since their levels are adjacent and the two bands are separated by at least three. Thus each reinsertion adds at least as many pairs as marked vertices.

If $w<s<z$, set $h=s-w$ and $a=z-w$, so $a>2h$ by properness. Take $T=P$ and $k=h$, obtaining $H=J_h(T)$ and $V_1=1+M_h(T)$. In the monotone walk, $H=a-h-1$ and $V_1=2h-1$. In the sorted walk with $w>0$, the ascent including the bottom contributes $a+w-h$ pairs to $H$. The $w-1$ descending vertices above the bottom each start one additional pair ending in the ascent. Thus $H=a+2w-h-1$. Its low vertices contribute $2w+h-1$ and its high vertices $h-1$ to $M_h$, giving $V_1=2w+2h-1$. The sorted walk attains the same $H-V_1=a-3h$ as the monotone walk. If $w=0$, it is the monotone walk.

If $z<s<w$, set $h=s-z$, $a=w-z>2h$ and take $T=-P$ and $k=a-h=w-s$. Again $H=J_k(T)$ and $V_1=1+M_h(T)$. The monotone walk has $H=h-1$ and $V_1=2h-1$. The sorted $T$ rises to $a+z$ and then falls to $a$. For $z>0$, the ascending internal vertices including the top give $z+h$ pairs, and the $z-1$ descending internal vertices after the top each end one more pair. Thus $H=2z+h-1$, and its low and high vertices give $V_1=2z+2h-1$. The same difference $H-V_1=-h$ is attained. At $z=0$ the sorted walk is monotone. Properness excludes $w,z\le s$, so the cases exhaust the theorem.

## Consequence for cutoff four

The cutoff-two result proves monotonicity of the restoring correction in the neutral transfer recurrence. Let $g_i=L_i-1$, and use $D_2(g;q)$ for the normalized trace polynomial whose first difference is the cutoff-two gap at each radius. The original cutoff-four polynomial equals its neutral form plus
$$
q\sum_j \sum_{h=2}^{g_j} U_{h-1}(q)D_2(g-he_j;q),
\qquad U_u(q)=1+q+\cdots+q^{u-1}.
$$
This follows from the separate transfer recurrences and the vanishing degree-zero gap, for any number of runs. See the derivation in [the six-run calculation](background/six-run-sorting.md#six-independent-recurrences).

Extend the designated run $i$ from one to two in a center of old length $n>2d$. The $j=i$ correction is empty on both sides because $g_i$ is zero or one. For any fixed $j\ne i$ and $h$, its contribution to the slope of the ball gap is
$$
\sum_{r=d-h+1}^{d-1}\bigl(G_{N+1}(r)-G_N(r)\bigr),\qquad N=n-h,
$$
where $G_N$ and $G_{N+1}$ are the cutoff-two gaps of the shortened profiles before and after extending run $i$. Their centers differ by one insertion, so the theorem compares them at each proper old radius. Complementing candidate words gives $G_N(r)=-G_N(N-1-r)$ for all integers $r$, and likewise for $G_{N+1}$. Each gap vanishes at negative radii and is nonnegative at proper radii by cutoff-two sorting.

For an interval $[a,b]$ with $a+b\le N-1$, reflecting and cancelling the contributions above the antisymmetry center makes the sum of $G_N$ equal its sum on $[a,\min(b,N-2-b)]$, excluding a possible zero central term. The analogous residual interval for $G_{N+1}$ is $[a,\min(b,N-1-b)]$ and contains the old residual interval. In the correction window, $a+b=2d-h\le N-1$, so termwise comparison on the proper old residual interval and nonnegativity on the additional proper new indices prove the claimed monotonicity.

In particular, the cutoff-four growth inequality would follow from the **neutral** cutoff-four growth inequality. The latter is still open in general.

## Extension to every even cutoff for six-run centers

For six runs the known neutral formulas have an additional slope property. Each summand of $E_4$ or $E_6$ is a nonnegative product of centered interval polynomials and a fixed monomial shift. The designated run length appears in exactly one factor $U_\ell$, possibly with $\ell=0$. Extending that run replaces $U_\ell$ by $U_{\ell+1}$. Their difference is $q^\ell$, leaving all other factors unchanged. Their formal degrees place the resulting product's center at $(n+\ell-1)/2$, where $n$ was the old length. This is at least $(n-1)/2$, so the first difference at each proper old radius is nonnegative. The same result for $E_2$ comes from the theorem above, and all other neutral degrees for six runs vanish.

Every restoring kernel in the full recurrence is a nonnegative symmetric unimodal polynomial about half its length shift. Express it as a nonnegative sum of uniform intervals centered at that shift. For any term present before and after growth, apply the reflection-window comparison to each interval. Its two shortened profiles differ by a bit insertion, and their neutral terms have the slope property just proved. The restoring terms appearing only after growth have a nonnegative first difference at proper radii because both the kernel and each neutral polynomial are symmetric unimodal with centers adding to that of the new profile. Therefore every positive length extension of a run in a six-run center weakly increases the sorting gap at every even cutoff and every proper old radius.

## Independent replay

Run `python3.11 -B check_cutoff_two_growth.py 13` from this directory. This tests the insertion identity, the two walk counts, the sorted slope formula and the gap inequality directly in the original linear definition, on 103,766 center-radius pairs through length thirteen. Lean now verifies the cutoff-two theorem for either inserted bit at any position in CutoffTwo.lean. The restoration consequence is a written argument.
