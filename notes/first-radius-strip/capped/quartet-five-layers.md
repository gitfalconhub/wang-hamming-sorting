# Five signed subset layers for four distinct changes

Use the [signed subset expansion](quartet-adversary-shortest-peers.md#subset-expansion) of the pure four-distinct-run difference, with $2p=m\ge8$, marked run 0 of length one, proper radius $2d<n$, and peer lengths $L_i\le d$. Put $L_S=\sum_{i\in S}L_i$ and $H=1-q$. The only nonempty subsets contributing to
$$
[q^d]\sum_S q^{L_S} R_S(q)/H^4
$$
have $|S|=p-3,p-2,p-1,p,p+1$. After division by $H^4$, the coefficients of these five layers have signs $+,-,+,-,+$, where zero is permitted. Only the $p-1$ layer needs the division for its sign. At $d=p+1$ the entire contribution of the $p$ layer can further be covered by the $p-1$ layer.

## The normalized traces

Let $F=\{0\}\cup S$, the set of flipped sites, and $f=|F|$. After the factor $-q$ at the mark is separated, an unflipped site of color $b$ has normalized factor $E_b+tO_b$, and a flipped one has $E_{1-b}-tO_b$. The normalization replaces the original change variable by $Ht$ and divides each factor by $H$ after separating the mark's $-q$. Here $E_c$ pins both endpoint bits to $c$ and $O_b$ switches the bit, with a factor $q$ when the arrival bit differs from $b$. The effective center bit is the pinned bit $c$, which is the original bit flipped on $F$.

For each admissible trajectory, choose the pinned bit at the only endpoint carrying it at a switch, or at the repeated endpoint if there is no switch. The segment between consecutive choices can contain at most two switches, one from each incident site. Differing effective bits force exactly one switch at that boundary. Equal effective bits allow zero or two switches. Let $e$ count flipped-to-flipped edges of the original alternating circle. The effective circle has $h=2(p-f+e)$ changes. There are $e$ flipped-to-flipped boundaries, and the other changing boundaries have two unflipped ends. Any equal-bit segment carrying two switches has one flipped and one unflipped end. Thus a degree-four trajectory uses $e+(4-h)/2$ flipped switches. The alternating-order contribution to the signed difference has common sign $(-1)^{f-p+2}$, including the mark and the subtraction of the original trace. Apart from this sign it is $q$ times a nonnegative polynomial of degree at most four.

There are $2p-f$ unflipped sites, so there are at most $2(2p-f)$ mixed-status edges. This proves $h\ge 2(f-p)$. Combined with $h\ge2(p-f)$, the original alternating term is zero unless $p-3\le |S|\le p+1$.

Every $R_S(q)$ is symmetric under $R_S(q)=q^6R_S(1/q)$. In fact write $J$ for the bit-swap matrix. At fixed $q,t$, both normalized types are affine in $X_b(q,Ht)=(I+HtJ)D_{b,1}$. Transposition of all factors is conjugation by a common matrix, since $(I+HtJ)X_b(q,Ht)^{\mathsf T}(I+HtJ)^{-1}=X_b(q,Ht)$. Hence reversing the factor order leaves the trace unchanged. The identity $qO_b(1/q)=O_b(q)^{\mathsf T}$, along with the unchanged diagonal pins, shows that the normalized fourth change coefficient is reciprocal in degree four. Multiplying it by the separated mark's factor $-q$ gives the stated symmetry. All these arguments can be read over the field of rational functions before extracting polynomial coefficients.

Antigravity's exact traces suggested a two-polynomial basis. At $q=-1$, one has $O_0=-O_1$, so a normalized factor depends only on its effective bit, including at flipped sites. The two factors $E_0+tO_0$ and $E_1+tO_1$ sum to the identity and commute. The trace is therefore order-independent at this value and $R_S(-1)=0$. By reciprocity, the numerator is $a(q+q^5)+b(q^2+q^4)+c q^3$, where $a=[q]R_S$ and $b=[q^2]R_S$. Its vanishing gives $c=2(b-a)$. In particular
$$
\frac{R_S}{(1-q)^4}
=a\,\frac{q(1+q)^2}{(1-q)^2}
+b\,\frac{q^2(1+q)^2}{(1-q)^4}.
$$
Both series factors have nonnegative coefficients at every radius. At residual radius $r\ge2$, their respective coefficients are $4(r-1)$ and $(r-1)(2(r-1)^2+1)/3$. At $r=1$ they are 1 and 0, and at smaller radii they both vanish. The reduction applies to every subset numerator, including outside the first strip. Lean checks the specialized matrix commutation and the polynomial factorization. [Lean proof](../lean/QuartetFirstStrip.lean)

The first mismatch coefficient also has a short expression. At $q=0$ each normalized factor is rank one. With $v_c$ the basis vector of effective bit $c$, an unflipped site has factor $(v_c+t v_{1-c})v_c^{\mathsf T}$, and a flipped site has $v_c(v_c-t v_{1-c})^{\mathsf T}$. In a trace of these factors, an unflipped-to-unflipped boundary gives $t$, a flipped-to-flipped boundary gives $-t$, and the $f-e$ flipped-to-unflipped edges with equal effective bit give $1-t^2$. The remaining contractions in alternating order give 1. In sorted order a mixed-status edge within a color block gives zero. If each block has constant status, only the two seams contribute, giving $t^2$ or $1-t^2$ and no fourth change term. Therefore
$$
[q]R_S(q)=[t^4](-1)^e t^{2(p-f+e)}(1-t^2)^{f-e}
=(-1)^{f-p+2}\binom{f-e}{2-p+f-e},
$$
with the binomial taken as zero if the lower index is negative or exceeds the upper index.

## Sorted contributions to the three upper layers

Let $a,b$ be the selected peer counts of colors 0 and 1. For the sorted trace, use the two eigenvalues and the four change-degree bounds from the [shortest-peer proof](quartet-adversary-shortest-peers.md#the-sorted-trace-through-degree-four). The all-large branch is absent at nonempty $S$. The all-small branch can contribute only if $|S|\ge2p-2$, because its lowest degree is $2+2(2p-1-|S|)$. Such subsets omit at most one peer, so their weight is at least $n-1-d\ge d$. They contribute zero at the proper capped radius, since $q$ divides $R_S$. For $|S|>p+1$, both mixed branches start above degree four. For $|S|\le p-4$, all nonempty subsets have no sorted fourth-degree term either, by the same degree bounds.

Write $x=\lambda_+-1$, so $\lambda_-=q-x$ and $x=(q/H)t^2-(q^2/H^3)t^4+O(t^6)$. The mixed projector overlap is $1-\chi$, where $\chi=t^2(1+q)^2/(H+2x)^2$. The following are the only surviving sorted terms through change degree four in the three upper layers. They include the signed mark factor and are the polynomial numerators after normalization.

| Peer count | Condition | Sorted numerator |
| --- | --- | --- |
| $p-1$ | $b=0$ | $(2p-4)q^2(1+q)^2-p(2p-3)q^3$ |
| $p-1$ | $b=1$ or $b=p-1$ | $-q^3$ |
| $p$ | $b=1$ or $b=p$ | $(2p-2)q^3-q^2(1+q)^2$ |
| $p+1$ | $b=2$ or $b=p$ | $-q^3$ |

For the first row, expand $-q(H+x)^{2p}(1-\chi)$ through change degree four and divide by $H^{2p-4}$. For the third row, use $qx(H+x)^{2p-1}(1-\chi)$ and the same denominator. In each $-q^3$ case exactly two large- or small-branch factors supply the two required powers of $t^2$, and the other factors use their constant terms in $t$. Equivalently its signed mixed-branch product is $-qx^2(H+x)^{2p-2}(1-\chi)$ through change degree four.

## The signs of the three upper layers

**Size $p-1$.** Here $f=p$ and the alternating trace can contribute only at $e=0,1,2$. When $e=0$, the flips fill the mark's parity class and there are no effective boundaries. An allowed trajectory chooses two disjoint internal pairs of consecutive sites. Each of the two orientations of a mixed pair is a perfect matching on the circle, of weight 1 for flipped then unflipped and $q^2$ for the other orientation. There are $\binom p2$ choices using two pairs from one matching, and $p(p-2)$ using one from each, since each pair conflicts with two from the other matching. Together with the first sorted row this yields
$$
R_S=\binom p2(q+q^5)+(2p-4)(q^2+q^4)-(p^2-5p+8)q^3.
$$
It gives nonnegative coefficients after division by $H^4$. Indeed rewrite it as $\binom p2 q(1-q^2)^2+(2p-4)q^2(1+q)^2$. The first summand divided by $H^4$ becomes $\binom p2 q(1+q)^2/H^2$, and both summands now have nonnegative coefficients.

For $e=2$, choose the incoming site at each of the four effective boundaries. Two are flipped-to-flipped, so the weight is $q^2$. There is no collision because each boundary has a different incoming site. Thus the positive alternating contribution covers a possible sorted subtraction of $q^3$.

For $e=1$, the two boundaries are one flipped-to-flipped and one unflipped-to-unflipped. They enclose two even effective runs, one beginning flipped and ending unflipped, the other beginning unflipped and ending flipped. If the latter run has length at least four, choose both boundary switches in the former run, at its incoming and outgoing ends. Their combined weight is $q^2$. Choose an internal flipped-to-unflipped pair, of weight 1, in the latter run. If the latter run has length two, the former has length at least four. Place both boundary switches in the latter run, of combined weight 1, and choose an internal unflipped-to-flipped pair, of weight $q^2$, in the former. This covers the same deduction. When $e>2$, no sorted correction occurs either, since each nonhomogeneous surviving sorted case has at most one flipped site of a minority color and hence at most two flipped-to-flipped edges.

**Size $p$.** Here $f=p+1$. The alternating coefficient vanishes unless $e=2$ or 3, and is nonpositive in the signed difference. Only the sorted cases shown in the table need further checking. They consist of one complete parity class plus a single flip of the other color. Then $e=2$, and the effective runs are one singleton and one run of length $2p-1$, both beginning and ending flipped. A trajectory uses its two forced boundary switches and one internal adjacent pair. There are $p-1$ flipped-to-unflipped internal pairs of weight 1 and $p-1$ of the reverse orientation of weight $q^2$. The two boundary switches, both at flipped-to-flipped boundaries, carry weight $q$ at an incoming site and 1 at an outgoing site. For one incoming switch only the placement on the long run avoids a collision at the singleton. For weight-1 internal pairs, this placement removes the first pair of the long run, and the all-incoming option removes that pair as well. For weight-$q^2$ pairs the reverse statement removes the last pair. Consequently the alternating contribution before subtraction is
$$
q\big((p-1)+(p-2)q+2(p-2)q^2+(p-2)q^3+(p-1)q^4\big).
$$
Combining it with the sorted numerator gives $R_S=-(p-1)(q+q^2+q^4+q^5)$. This completes the nonpositive layer.

**Size $p+1$.** Here $f=p+2$. The alternating trace can contribute only with exactly four flipped-to-flipped boundaries and no unflipped-to-unflipped boundaries. Its contribution to the difference is nonnegative. In each case with a sorted subtraction, the flips fill an entire parity class plus two sites of the opposite class, so all four boundaries indeed occur. At least one effective run has length at least two because there are $2p\ge8$ sites and just four effective runs. Starting at its outgoing boundary, choose two consecutive outgoing sites and then two incoming sites around the circle. The only possible collision would have been in the chosen long run, and there the two selected sites differ. The two incoming switches give exactly $q^2$. This covers the possible subtraction of $q^3$.

The first two layer signs follow from the [previous explicit formulas](quartet-adversary-shortest-peers.md). Together these results leave just the two negative layers of sizes $p-2$ and $p$.

## Matching the alternating traces at all radii

The alternating component of the size-$p$ loss already has a matching into the alternating component of the size-$p-1$ credit, at every radius and for arbitrary positive lengths. The total number of flipped switches in the normalized trace is exactly $f-p+2$, as counted above. It is therefore three in the size-$p$ layer and two in the previous layer. Keep the four switch sites, the phase of the complete trajectory, and all diagonal pins fixed. At a switch the off-diagonal factor only uses the flip status for its sign, so deleting one flipped switch peer changes that sign and no other mismatch exponent. It also decreases $L_S$ by that peer's length.

For a fixed trajectory whose mark does not switch, the four possible triples of flipped switches are indexed by their missing site $i$ in cyclic order. Delete the following site from that triple. The resulting four pairs are distinct and each belongs to its originating triple. When the mark switches, the negative choices consist of the mark and two of the three switched peers. Index the three options by their missing peer and retain only the following peer, together with the mark. Again this is injective. The accompanying [Lean file](../lean/QuartetChoices.lean) checks both finite matchings.

The resulting credit has the same number of choices of offsets through the kernel $[q^j]H^{-4}=\binom{j+3}{3}$ at its own mismatch shift. Its usable radius is at least that of the source, since the deletion lowered $L_S$. The assignments are disjoint between trajectories and can be summed. This absorbs the whole alternating-order size-$p$ loss into the previous alternating layer. The sorted-order corrections from the table still contribute to the combined layers.

## Canceling the size-$p$ layer at $d=p+1$

Only unit-length subsets can contribute to the size-$p$ layer, and their available residual radius is one. The leading-coefficient identity gives a loss of $p-1$ at $e=2$ and 1 at $e=3$. Distribute the former loss equally over all $p$ peer deletions, each of which leaves at most two flipped-to-flipped edges. Distribute the latter equally among the peer deletions incident to a flipped-to-flipped edge. At least three peer endpoints are available, since three edges in a proper subset of a circle meet at least four vertices and only the mark is forbidden. Every destination has size $p-1$, residual radius two, and $e'=0,1,2$ flipped-to-flipped edges. It also has exactly $e'$ unflipped-to-unflipped edges, since its flipped and unflipped sets have equal sizes.

- At $e'=0$, every available addition has two flipped neighbors and leads to an $e=2$ source. The total charge is at most $p-1$, while the leading coefficient alone supplies $4\binom p2$ at residual radius two.
- At $e'=1$, at most two additions have exactly one flipped neighbor, namely the ends of the unique unflipped-to-unflipped edge. There are at most $p$ additions with two flipped neighbors. Thus the total charge is at most $2+p/3$, while the leading coefficient supplies $4(p-1)$.
- At $e'=2$, at most one addition has no flipped neighbors, since the unflipped circle has only two unflipped-to-unflipped edges. At most four additions have one flipped neighbor. The charge is therefore at most $1+4/3$, while the leading coefficient supplies 4.

In each case the second mismatch coefficient is nonnegative and any sorted subtraction starts at degree three. These bounds pay every negative size-$p$ contribution, so at the first radius strip the remaining sign question can use the empty subset, the first two layers, and any surplus from the size-$p-1$ layer.

## Exact and formal checks

The [exact replay](check_quartet_five_layers.py) checks all subset polynomials through 16 runs, verifying the reciprocal identity, the sorted upper branches, the signs, the leading coefficient, and the first-strip charge. It checks 43,648 polynomials and 1,296 receiving subsets. The receiving-subset check includes every possible size-$p$ source, so the same specific deletion charges apply to any smaller collection of unit-length sources. [QuartetChoices.lean](../lean/QuartetChoices.lean) checks the change-support bound, the upper sorted branch inequalities, the factorization, the leading coefficients, and the charge inequalities. The matrix normalization and deletion assignment above are written proofs.

Antigravity found that the partial sum stopping at size $p-2$ can be negative even in the first strip with eight extra bits. At $L=(1,5,1,1,5,1,1,1)$ it is $-86$, and the full sum is 21. At $L=(1,1,1,5,1,1,1,5,1,1)$ it is $-152$, and the full sum is 61. Both values were independently replayed from the signed subset polynomials.

In the first radius strip a descent by shortening some peer can fail. At $m=20$, $d=11$, the profile $(1,1,2,2,2,1,2,1,1,2,1,1,2,1,1,1,2,1,1,1)$ has pure slope 1371. Shortening any one of its seven length-two peers gives one of $1872,1481,1613,1589,1550,1613,1675$, in cyclic order from the mark. Each shortened profile is still proper and capped. The replay computes these eight values from the individual quartets independently of the rolling transfer used to find the example.
