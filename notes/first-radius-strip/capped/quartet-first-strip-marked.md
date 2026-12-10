# The first radius strip with at least 84 runs

Let $m=2p$, $L=(1,L_1,\ldots,L_{2p-1})$ be an alternating circular profile, and let $n$ be its length before doubling the marked singleton. Suppose $p\ge 42$, $d=p+1$, $2d<n$, and $L_i\le d$. Then the [four-distinct-run slope](distinct-transition-reduction.md) is strictly positive. There is no restriction on the number of one-bit runs or the excess $n-m$.

## Separate the two orders

As in the [first-cut regrouping](quartet-pairing.md), the signed marked increment in an order is $P-S$. Here $P$ counts candidates with a switch inside the doubled mark and one in each of three other distinct run factors, at distance at most $d$. Here a switch in a peer factor can occur at that factor's entry edge. The count $S$ consists of candidates at distance exactly $d$ with the old mark mismatched and unswitched and with one switch in each of four other distinct factors. The factors for $P$ have mismatch weight $q O_0(q)$ at the mark and $U_{L_i}(q) O_{b_i}(q)$ at each switched peer. For $S$ the old mark contributes $q$.

Use the signed sorted numerators in [the five-layer expansion](quartet-five-layers.md). Write $z=p-1$ and $h_0=\#\{i>0: b_i=0,L_i>1\}$, taking the marked color to be 0. With $H=1-q$, the empty contribution to $P_{\rm sort}-S_{\rm sort}$ is
$$
g(p)=[q^{p+1}]q^2(1+q)^2/H^4=p(2p^2+1)/3.
$$
The all-small sorted branch could start in change degree four only at subset size at least $2p-2$. Such a subset has length weight at least $2p-2\ge d$, beyond the current coefficient after the extra factor $q$. The remaining terms that can be nonzero all select homogeneous color-0 peers. At subset sizes $p-3,p-2,p-1$, respectively, the available residual radii are $4-E,3-E,2-E$, where $E$ is the selected excess. The relevant sorted coefficients are
$$
\begin{array}{c|rr}
& E=0 & E=1\\\hline
p-3 &-4 &-1\\
p-2 &2p-8 &-1\\
p-1 &2p-4 &0
\end{array}
$$
and all larger $E$ give zero. At sizes $p,p+1$ the respective residual radii are at most one and zero, so the other sorted rows do not contribute.

A subset of size $p-3$ omits two of the $z$ color-0 peers. At size $p-2$ it omits one. If $h_0=0$, all three rows sum to $-2p$. If $h_0=1$ and that run has length two, the rows sum to $-2p-\binom{p-1}{2}$. If $h_0=1$ and that run is longer, the sum is $-2p$. If $h_0=2$, the first row supplies at most one loss of 4 and at most $2(p-3)$ losses of 1, and the second row supplies at most two losses of 1. If $h_0=3$ there are at most three losses of 1 in the first row. If $h_0\ge 4$ all are zero. Thus
$$
 P_{\rm sort}-S_{\rm sort}\ge g(p)-2p-\binom{p-1}{2}.
$$

## Count the marked-switch trajectories in the alternating order

For each trajectory in $P_{\rm alt}$ or $S_{\rm alt}$, let $F$ contain the mark and every *unswitched* mismatched peer. Every peer outside $F$ that switches can be sampled at its matched endpoint. At the mark in $P_{\rm alt}$, sample the mismatched endpoint. In $S_{\rm alt}$ the mark is already mismatched. The sampled center is therefore the original alternating center flipped on $F$. Its effective bits have $2(p-f+e)$ changing boundaries with $f=|F|$ and $e$ the number of flipped-to-flipped edges. Each changing boundary takes one switch. Each other boundary takes zero or two switches. In particular the number of flipped switches is $e+(4-2(p-f+e))/2=f-p+2$. For $P_{\rm alt}$ the mark is the unique flipped switch, so $f=p-1$, and $e$ is 0 or 1. For $S_{\rm alt}$ there are no flipped switches, so $f=p-2$, $e=0$, and the four boundary switches exhaust the choices.

Suppose $P_{\rm alt}$ has $e=0$. Then $F$ is independent and has $p-1$ sites. The two effective runs use one switch at each of their boundaries, with the remaining two switches paired across an equal-bit edge incident to the mark. There are two possible paired edges. The pair uses a flipped site and an unflipped peer, with mismatch weight 1 if the mark is first and $q^2$ if the mark is second, after taking out the mark's extra $q$. Both switches have their selected endpoints fixed by the pair. For any fixed $F$ the remaining radius after the $(p-2)$ or more mismatches at unswitched peers and the mark's extra mismatch is at most two. Bounding every $U_L$ by $H^{-1}$, and each boundary by $1+q$, gives an upper bound of
$$
[q^2](1+q)^2(1+q^2)/H^4=20
$$
per support. The series coefficients increase up to this index. The anchored cyclic gaps from the mark have size at least two and sum $2p$, so their total excess above size two is two. There are $\binom p2$ supports.

Suppose $P_{\rm alt}$ has $e=1$. The four switches must occur at the four effective boundaries. The unique flipped-to-flipped boundary contains the mark because the mark is the only flipped switch. Delete that unmarked neighbor from $F$ and call the resulting independent support $D$. Then $D$ has $p-2$ flips, one of them the mark. Its cyclic gaps have total excess four above size two. A gap is long if its size is at least three. The gaps immediately before and after the mark are the left and right gaps.

Let $W$ be the sum of the selected peer lengths of $D$, and set $\delta=d-W-1\le 3$. Group all $e=1$ marked-switch contributions by $D$, and compare them to the $S_{\rm alt}$ contributions with the same independent support. If the right gap has size $g\ge 3$, the originating support is obtained by adding the run at site 1 to $D$, indexing from the mark at 0 clockwise. Its flip replaces boundary $(1,2)$ by $(0,1)$ and leaves the other three effective boundaries as they were. The mark switches on the new boundary, arriving matched. After the common $q^{W+1}$ is taken out, the original marked-switch term is the coefficient at $\delta$ of
$$
q^{L_1}A/H,
$$
where $A$ counts the legal choices at the other three boundaries, with their peer offset weights. The shell can use at least $qU_{L_1}A$, placing the switch at the outgoing endpoint 1 of the old boundary. This endpoint cannot collide with another choice because its preceding edge $(0,1)$ in $D$ has equal effective bits. The mirror operation in a long left gap uses a marked switch arriving mismatched and an old boundary switch at the incoming endpoint $-1$. Its analogous terms are $q^{L_{-1}+1}A/H$ and $U_{L_{-1}}A$. Again the old endpoint cannot collide, since its following edge $(-1,0)$ has equal effective bits in $D$.

In either orientation the coefficient of the difference is at most the coefficient of $q^2 A/H$. For example $q^{L_1}/H-qU_{L_1}\le q/H-q=q^2/H$ coefficientwise. On the left $q^{L_{-1}+1}/H-U_{L_{-1}}\le q^2/H-1$. At $\delta\le 3$, the resulting allowance is at most $A_0+A_1\le 7$. There is at most one all-incoming choice, at most three legal choices with exactly one outgoing change, and at most three offset placements of total degree one in an all-incoming choice. When just one marked gap is long, this assignment uses each shell trajectory at most once.

## Remove the cubic number of possible deficits

Suppose $D$ has four long gaps and just one long marked gap. Its four long gaps each have size three, and all four effective runs have length at least two. At the old boundary in the long marked gap, the shell can take either endpoint without a collision. The other three boundary factors now multiply independently, with $A=\prod_{i=1}^3 B_i$ and each $B_i$ of the form $U_{L_a}+qU_{L_b}$. Replacing the two lengths at the nearest old boundary by 1 only raises the upper bound for the difference. The right difference at residual $\delta$ is then bounded by $[q^\delta](q^2/H-1)A$, and the left one by $[q^\delta](q^2/H-1-q)A$.

At $\delta\le 2$ both bounds are nonpositive, using $A_0=1$ and $A_2\ge 3$. At $\delta=3$ the right and left bounds are at most 3 and 0 respectively. For $A=(1+q)^3$ these are exact values of the two bounds. Increasing any boundary length adds a monomial $q^j$, $j\ge 1$, to one factor. Any increase in $A_1$ comes from $j=1$ and increases $A_3$ by at least as much, since the remaining two factors have product coefficient at degree two at least one. The other possible changes to $A_2,A_3$ only help.

Consequently only the right side at $\delta=3$ can still owe anything. Its independent support $D$ has only unit peers, and its first clockwise flipped peer is at site 3. If site 2 is nonunit, its additional $q$ term in the incoming endpoint choice adds shell coefficient at least $A_2\ge 3$, covering the remaining deficit. Otherwise replace the flipped site 3 by site 2, giving $D'$. This support is independent, its peer-weight sum is unchanged, and both of its marked gaps are now short. Its next gap has gained one unit of length, so it retains at least three long gaps. It had no assigned marked-switch contribution because both marked gaps are short. In its shell, the boundary choices with just one incoming and three outgoing switches are legal precisely when the incoming boundary leads into a long effective run. They contribute $[q^3]$ at weight at least one per long gap, so provide at least the three units of credit needed. Each $D'$ is used at most once, since its first clockwise flipped peer can only be moved back from site 2 to site 3.

## Pay the independent marked-switch contributions

An independent marked-switch support $F$ has gap excess two. Suppose both marked gaps of $F$ are short and the excess is split between two gaps of length three. Its total marked-switch count is at most 20 as above. Distribute it evenly among supports $D$ obtained by deleting one peer from $F$, excluding the endpoints of the two long gaps, the two flipped neighbors of the mark in the support, and the second clockwise flipped peer. There are $p-2$ peers in $F$ and at most seven exclusions, so there are at least $p-9$ destinations. Each deleted site merges two size-two gaps into a size-four gap. Thus $D$ has two gaps of length three and one of length four, and both marked gaps are still short.

As both marked gaps are short, $D$ has no local marked-switch contribution from a support with one adjacent pair. It is also distinct from the shells reserved for the preceding right-gap assignment. A recipient of that assignment with just three long gaps must obtain its length-four gap by moving the right-gap excess into the gap meeting the first clockwise flipped peer on its right. In the present assignment the length-four gap is newly merged. To place it there would require deleting the second clockwise flipped peer, which is excluded.

The destination $D$ determines its source $F$ uniquely. An independent extension can add a flip only in a gap of length at least four, and here the unique size-four gap has only one legal position. If the source contributes, its residual radius after the mark's first mismatch is nonnegative. At $D$ this residual is raised by the positive length of the deleted peer, and lies in $\{1,2,3\}$ since $D$ contains $p-3$ peers. For any such residual $j$, choose exactly $j$ consecutive outgoing switches at the four effective boundaries and incoming switches at the rest. With $1\le j\le3$, the choices are legal precisely when the block starts at the exit of a long effective run. Indeed a collision could only use the incoming and outgoing endpoints of the singleton just before the block's first boundary. There are three long effective runs, and the zero-offset choices have mismatch degree $j$, providing at least three shell contributions. For $p\ge16$ these cover the assigned charge $20/(p-9)$.

The remaining independent supports have either a single gap of length four, at most $p-1$ choices, or have two gaps of length three with at least one marked, at most $2(p-2)$ choices. We allow 20 at each of these supports.

## The remaining quadratic allowance

Put $x=p-4$. With exactly one long marked gap and at most three long gaps overall, for either marked orientation the number of supports is $1+3x+3\binom x2$. Distribute the four units of gap excess among that marked gap and zero, one or two of the $x$ unmarked gaps. The allowance is 7 per support. With both marked gaps long, the number of supports is $3+3x+\binom x2$. Write $a=L_1,b=L_2,c=L_{-1},e=L_{-2}$. The two old boundaries can simultaneously choose their near-mark endpoints $1,-1$, of combined weight $qU_a U_c$. Neither choice can collide with the other two boundaries. Let $A$ count the legal choices on those other two boundaries. In the two possible marked-switch contributions, discard any collisions with the far-end choices at the other marked boundary. Then the local difference is bounded above by $[q^\delta]A B$, with
$$
 B=\frac{q^a(U_c+qU_e)+q^{c+1}(qU_a+U_b)}{H}-qU_a U_c .
$$
Here $B_0=0$, $B_1\le0$, $B_2\le3$, and $B_3\le6$. For degree one the right contribution is at most 1, the left is zero, and the shell supplies 1. At degree two, if $a=1$ the right contribution is $2+\mathbf1_{c\ge2}$ and the shell supplies $\mathbf1_{c\ge2}$, while the left contribution is at most 1. If $a>1$, each contribution is at most 1. At degree three the right and left terms are at most 3 each when $a=c=1$. If $a=1,c\ge2$, the right term is at most $4+\mathbf1_{c\ge3}$, the left is at most 1, and the shell supplies at least $\mathbf1_{c\ge3}$. The two terms are bounded by 2 and 3 when $a\ge2,c=1$, and by 3 and 1 when $a,c\ge2$. Since $A_0\le1$ and $A_1\le4$, the allowance is at most $6+4\cdot3=18$ for every $\delta\le3$. Thus
$$
 P_{\rm alt}-S_{\rm alt}
 \le 20(3p-5)+14(1+3x+3\binom x2)+18(3+3x+\binom x2).
$$
Subtracting this bound from the sorted lower bound gives a cubic in $v=p-42$, equal to $186+1134v+111\binom v2+4\binom v3$. Equivalently, it is $(4v^3+321v^2+6479v+1116)/6>0$ for $v\ge0$. The [accompanying Lean file](QuartetFirstStripMarked.lean) checks this reserve inequality. The [exact replay](replay_quartet_first_strip_marked.py) confirms the local bounds on 233 profiles, with 171 right deficits and 2,662 independent support charges paid by separate shell supports. The trajectory analysis and credit assignment are written proofs.
