# Removing the first cut in a shell word

Complement so that the marked color is 0. Erase the mark, leaving the peer word $B$ of length $N=n-1$. A cut is just before a peer site, including a run's first site. Write $\ell=d-1$. In either order, use the [four-distinct-run formula](distinct-transition-reduction.md) to write the pure slope as the change from the original order to the sorted order in $P-S$. Here $P$ counts marked switch contributions and $S$ counts the absolute value of marked no-switch contributions. The shell $S$ consists of peer words with four cuts in distinct peer runs, initial state 1 before the first peer, and peer distance $\ell$. For three cuts in distinct peer runs, $P$ counts both phase choices. The initial state-0 word qualifies if its peer distance is at most $\ell$, and the initial state-1 word qualifies if its distance is at most $\ell-1$.

## An injection for one of the orders

In the sorted order let $Z$ be the length of the color-0 peer block, consecutive immediately after the mark. If $Z\ge d-2$, every shell word has its first cut in the color-0 block. Otherwise all four cuts are in the color-1 block, and the starting state 1 incurs the cost $Z$ plus two nonempty mismatch intervals there. Its distance would be at least $Z+2\ge d$, exceeding $\ell$.

Remove a shell word's first cut and switch its initial state from 1 to 0. This flips just the prefix of $j$ sites before that removed cut from mismatching to matching. The remaining three cuts still occupy distinct peer runs. The peer distance falls by exactly $j$, so the result counts in the initial state-0 part of $P$. Reconstruct the removed position uniquely from $j=\ell-H_B(x)$, where $x$ is the three-cut result. This proves $P_{\rm sorted}-S_{\rm sorted}\ge0$. Lean checks the [cardinality step](QuartetPairing.lean) from the cost and recovery laws. The encoding of transfer terms as words and the monochromatic prefix argument here are written proofs.

## A family with a nonnegative full quartet sum

Let $m=2p$. In any original-order contribution to $P$, the cut inside the newly doubled mark has one matched bit and one mismatched bit. Sample a matching candidate bit in each run when possible. Sampling cannot add changes. To turn the alternating sequence of $m$ center-run bits into one with at most four changes requires at least $p-2$ mismatching sampled bits, because each bit can account for at most two changes. Each mismatch costs its own run's full length. This is the same weighted sampling inequality used in the [shortest-runs proof](shortest-runs-bound.md). The mark's sampled bit matches, so the $p-2$ fully mismatching runs must be peers and the extra mismatching bit within the mark costs one more.

Thus the original-order $P$ vanishes whenever the sum of the $p-2$ shortest peer lengths is at least $d$. Together with $Z\ge d-2$, this proves the quartet sign. The short-peer condition alone in fact implies $Z\ge d$, since the color-0 peer block contains $p-1$ peer runs. This includes all eligible profiles with every peer length at least two and $d\le m-4$. The shortest old run sum can be at most $d$ in this family. For instance, with eleven length-two peers and $d=7$, exact enumeration gives $(P,S)=(453,307)$ sorted and $(0,35)$ alternating. The quartet sum is 181.

## The next radius when every peer length is at least two

Suppose every peer length is at least two and $d=m-3=2p-3$. In an original-order word counted by $P$, the mark's internal change costs exactly one mismatch. The remaining mismatch budget is $2(p-2)$, and the sampled run sequence must mismatch at least $p-2$ peers. Therefore it mismatches exactly $p-2$ length-two peers, and every peer word is constant. The missed peers form a nonadjacent set $M$ in the circle. In fact, if any two were adjacent, the missed set would have fewer than $p-2$ components. Each component removes precisely two changes from the alternating run-color sequence, so the sampled word would exceed cutoff four.

For fixed $M$, the peer word is fixed. If both neighboring peers of the mark are missed, either orientation of its internal cut adds two changes to the four in the sampled sequence. If exactly one neighboring peer is missed, at most one of the two orientations preserves the four changes. If neither is missed, both preserve four changes, but one orientation puts both a seam cut and an internal cut in the marked run, which is forbidden. Thus there is at most one admissible word per support $M$. For every support with exactly one missed neighbor, construct an original shell word by keeping the peer word and making the single old mark mismatched. Its distance remains $d$. The missed set gains the single mark adjoining an existing component, so it still has $p-2$ components and the candidate has exactly four cuts, all in distinct run entries. The shell word recovers $M$ uniquely. Only the supports missing neither neighboring peer can remain unpaired. Their available peers lie in a path of length $2p-3$, with at most $\binom{(2p-3)-(p-2)+1}{p-2}=\binom p2$ independent sets of size $p-2$. The count follows by subtracting $j-1$ from the $j$-th selected index, converting spaced indices to an ordinary increasing list. Hence $P_{\rm orig}-S_{\rm orig}\le\binom p2$.

We now count at least $\binom p2$ initial state-1 triples in the sorted order. These all survive the first-cut injection, whose image lies entirely in the initial state-0 class. It is legal to choose the order within each sorted color block in this proof. The total slope is invariant under such a permutation because the transfer factors for a common color commute. If fewer than $p-2$ peers are length two, the shortest-peer criterion already applies. Otherwise let $r_b$ be the number of length-two peers of color $b$, with $r_0+r_1\ge p-2$. Put $s_b=\min(r_b,p-3)$. At the two ends of each peer block put $\lfloor s_b/2\rfloor$ and $\lceil s_b/2\rceil$ length-two runs, respectively. These groups are disjoint because there are $p-1$ color-0 peers and $p$ color-1 peers.

- Choose one color-0 cut at either of its first two sites, and two color-1 cuts, one in each short group. The distance is the length of the first color-0 prefix before its cut, plus the color-1 prefix before its first cut and the color-1 suffix from its last cut. It is at most $1+2(\lfloor s_1/2\rfloor-1)+1+2(\lceil s_1/2\rceil-1)+2=2s_1\le2p-6$. This gives $8\lfloor s_1^2/4\rfloor$ triples, with count zero if a short group is empty.
- Choose two color-0 cuts, one in each short group, and one color-1 cut among its last two sites. The distance is the length of the color-0 prefix before its first cut, plus the color-0 suffix from its last cut and the color-1 suffix from its cut. It is at most $2(\lfloor s_0/2\rfloor-1)+1+2(\lceil s_0/2\rceil-1)+2+2=2s_0+1\le2p-5$. This gives another $8\lfloor s_0^2/4\rfloor$ triples.

Both bounds are at most $d-2$, the requirement for the initial state-1 class. For $p\ge7$, if some $s_b=p-3$, that color alone gives at least $2(p-3)^2-2\ge\binom p2$. Otherwise $s_0+s_1\ge p-2$. The total is at least $2(s_0^2+s_1^2)-4\ge (p-2)^2-4\ge\binom p2$. For $p=4,5,6$, choose cuts of the first type in the first two positions of the color-0 peer block and the first and last two positions of the color-1 peer block. Choose cuts of the second type from the first and last two positions of the color-0 peer block and the last two of the color-1 peer block. These end groups lie in distinct runs since every peer run is length two or more. For $p=4$, seven choices of the first type and four of the second meet $d-2=3$. For $p=5,6$, all sixteen choices meet $d-2$. This proves the required sorted lower bound. The numerical comparisons are checked in [QuartetPairing.lean](QuartetPairing.lean).

Combining the original-order upper bound and the sorted lower bound proves the sign for **every eligible profile with all peers of length at least two and $d\le m-3$**.

## All radii when every peer has length two

In this family the old length is $2m-1$, so the only further proper radii are $d=m-2,m-1$. Put $d=2p-r$, with $r=2,1$. For either $r$, the distinct-run slope is a polynomial in $p$ of degree at most four on $p\ge16$.

For the alternating order use $A_b=A_{b,2}$ from the [transfer formula](distinct-transition-reduction.md). The peer product is $A_1(A_0A_1)^{p-1}$. At $t=0$, $A_0A_1=q^2I$. Put $R=q^{-2}A_0A_1-I$ and expand $(I+R)^{p-1}=\sum_{j=0}^4\binom{p-1}{j}R^j\pmod{t^5}$, in Laurent polynomials in $q$. Each $R$ starts in positive change degree. The factored $q^{2(p-1)}$ reduces the cutoff to the fixed index $2-r$. All remaining transfers, including the marked difference, are independent of $p$. This gives degree at most four.

For the sorted order, fix the initial phase and the number $k_b$ of selected peer runs of each color. There are $k=k_0+k_1=3$ for $P$ and four for $S$. Fix also the offset of the cut in each selected length-two run, with two choices per run. Between cuts within a color block, the unselected runs occupy $u_b$ mismatching and $v_b$ matching gap slots in some fixed order. Their total count is $T_b=p-a_b$, with $a_0=1+k_0$, $a_1=k_1$, and $u_b+v_b=k_b+1$. When both kinds are present, the number of placements with exactly $z_b$ mismatching unselected runs is
$$
 \binom{z_b+u_b-1}{u_b-1}\binom{T_b-z_b+v_b-1}{v_b-1} \quad (0\le z_b\le T_b).
$$
If a kind is absent, all unselected runs have the same phase and there are no cuts in that block, so the contribution is one with either $z_b=0$ or $z_b=T_b$. In the ball counts, the cost is a fixed integer for the selected runs plus $2(z_0+z_1)$, so the threshold is $z_0+z_1\le p+c$. Use the difference of adjacent ball counts for the shell. The constants $c$ all lie between $-6$ and $0$, since $r\le2$, each selected run contributes at most two, and the radius adjustments are at most two.

Subtract any forced constant-block $z_b$ from the threshold, and impose the mixed-block upper bounds by inclusion-exclusion. For a set of violated bounds translate the corresponding variables by $T_b+1$. The translated count is a sum of a polynomial over a quadrant simplex with upper sum an affine function of $p$. If that upper sum is negative its count is zero. Its sign is fixed on $p\ge16$, since the slope is $-1,0$, or 1 and the constant terms are bounded by $|c|+a_0+a_1+2\le13$. For a nonnegative affine upper sum, a sum of a degree-$D$ polynomial over an $e$-variable integer simplex gives a polynomial of degree at most $D+e$, by expanding in products of binomial coefficients and summing them. Here $D\le k-e$ because there are $k_b-1$ polynomial degrees per mixed block. The degree is at most $k\le4$. This proves the sorted polynomiality claim.

The exact evaluator gives these slope values on the Newton interpolation interval.

| $p$ | $d=m-2$ | $d=m-1$ |
| ---: | ---: | ---: |
| 16 | 119374 | 134080 |
| 17 | 154631 | 174760 |
| 18 | 197148 | 224043 |
| 19 | 247856 | 283062 |
| 20 | 307742 | 353020 |

The forward difference coefficient vectors at $p=16$ are $(119374,35257,7260,931,56)$ and $(134080,40680,8603,1133,70)$. They are positive, giving both signs for every integer $p\ge16$. The finite cases $4\le p\le15$ also have positive slopes, with respective minima 126 and 92. The proof uses exact evaluation only in these finite and Newton interpolation checks.

To replay, compile [check_capped_neutral.cpp](check_capped_neutral.cpp) and invoke `--profile-distinct` with each radius followed by the lengths. For example at $p=4$, `--profile-distinct 6 1 2 2 2 2 2 2 2` gives coefficient 126 at four changes. The cumulative slope reported in the same line includes two-change terms, so use the last of the three reported change coefficients.

## All radii for equal peer lengths

More generally, let every unmarked length equal a common integer $L$. The case $L=1$ has no eligible radii. For $L\ge2$, the shortest-peer condition proves the sign at $d\le (p-2)L$. Put $g=pL-d$. The remaining proper radii satisfy $\lceil L/2\rceil\le g<2L$. We can treat this entire region with a finite coefficient calculation.

**Polynomial in the length and deficit at fixed $p$.** Fix a choice of cut runs and the phase in either order. Each selected peer contributes a factor $U_L$ and a one-bit mismatch shift of zero or one. The unselected peers cost $LR$, where $R$ is their number mismatching. In $P$, the number of offset choices in the three selected peers, each between zero and $L-1$, is a cumulative bounded-composition count. In $S$, take the difference of two such cumulative counts in four peers. With $k=3,4$ and a fixed mismatch threshold $A$, inclusion-exclusion gives the count
$$
 C_k(A)=\sum_{j=0}^k(-1)^j\binom kj\binom{A-jL+k}{k}_{+},
 \qquad \binom{u+k}{k}_{+}=0\quad\text{if }u<0.
$$
Every argument $A-jL$ is of the form $hL-g-\beta$ with $h$ an integer and $1\le\beta\le6$, accounting for the selected mismatch shifts and the at-most-two adjustment to the radius. Therefore the slope has degree at most four in $(L,g)$ on any integer region where these signs are fixed.

For $L\ge16$, only $h=1,2$ can change this sign in the target domain. Use the following disjoint regions, with $a,b$ nonnegative integers in each row.

| Region | Coordinates |
| --- | --- |
| $g\le L-8$ | $L=16+2a+b,\ g=8+a+b$ |
| $L+8\le g\le2L-8$ | $L=16+a+b,\ g=24+2a+b$ |
| $-7\le g-L\le7$ | $L=16+a,\ g=L+c$, for each fixed $-7\le c\le7$ |
| $-7\le g-2L\le-1$ | $L=16+a,\ g=2L+c$, for each fixed $-7\le c\le-1$ |

The first parameterization uses $a=L-g-8$ and $b=2g-L$, so the constraint $g\ge\lceil L/2\rceil$ requires no parity split. The second uses $a=g-L-8$ and $b=2L-g-8$. At every smaller $L$, retain each eligible $(L,g)$ as a fixed pair.

**Polynomial in $p$ for fixed $(L,g)$.** The equal-length alternating transfer proof applies with $q^L$ replacing $q^2$, so its degree is at most four after shifting the radius to $L-g$. In the sorted order fix the cuts per block, the phase, and the $k$ offsets within the selected peer runs. The unselected mismatching count must obey a bound $R\le p+c$, or an equality represented by two such bounds. Here $-7\le c\le0$ since $g<2L$ and the selected mismatch cost is at most $4L$. Apply the same gap-composition and inclusion-exclusion calculation as for $L=2$. The affine simplex cutoff has sign fixed on $p\ge16$, because its slope is $-1,0,1$ and its constant term has absolute value at most $|c|+a_0+a_1+2\le14$. The degree is at most four.

The two separate polynomial bounds suffice for a mixed Newton expansion. At fixed length coordinates use the five forward differences in $p-16$. Each coefficient is then a linear combination of polynomials of total degree at most four in the length coordinates, so it has the same degree bound there. Below $p=16$ keep $p$ fixed and only expand in length coordinates. The exact replay checks 5,355 Newton coefficients in these regions by rolling transfer, of which 544 are zero and the rest positive. At another 48 seeded points beyond the interpolation grid, direct transfer agrees with the polynomial reconstruction. The sign is nonnegative because the factors $\binom{x}{j}$ in the expansion are nonnegative for integer $x\ge0$. Lean checks the large-region arithmetic coverage in [QuartetPairing.lean](QuartetPairing.lean). The polynomiality is a written proof and the finite coefficient calculation is an exact computer check.

## The unrestricted rooted difference

For each initial state-0 word $x$ with three cuts in distinct runs, write $D=H_B(x)$ and let $J$ be the index of the first site of its first cut's run, with sites numbered from zero. Define $h(j)$ as the number of zeros minus the number of ones before site $j$ of $B$. Then in either order the exact first-cut regrouping is
$$
 P-S = \sum_x \left(\mathbf 1_{D\le \ell}+
    \mathbf 1_{N-D\le \ell-1}-\#\{0\le j<J:h(j)=\ell-D\}\right).
$$
For the shell preimage, start from phase 1, insert the removed cut at $j$, and keep every later cut. This is allowed precisely before the first selected run. The change in peer distance from the state-0 word is $h(j)$, so the level condition is exact. Each shell word is assigned once by removing its first cut. The sum with the third term replaced by its minimum with $\mathbf 1_{D\le \ell}$ is an upper bound. In the sorted order with $Z\ge d-2$, that replacement is exact by the injection. Applying the same upper bound to the alternating order can discard necessary cancellations. At $(1,1,1,1,2,1,2,2)$, $d=5$, the alternating value is 22 and its upper bound is 38, exceeding the exact sorted value 36.

There is also a regrouping using every way of removing one of the four cuts. Fix a triple, start from the phase-1 peer word, and track the distances when inserting an extra cut before successive sites. This unit-step walk has endpoint distances adding to $N$, because the cut before the first site complements the whole word and the cut after the last site changes no sites. Its visits to $\ell$ before sites in unselected runs describe shell preimages. Summing those visits over triples counts each shell word four times. Even after averaging the sorted order over all permutations of the runs within each color, the resulting comparison can fail one triple at a time. At $(1,1,1,1,1,2,2,2)$, $d=5$, the summand for the triple of run indices $(1,2,3)$, scaled by four, is 4 alternating and $112/144$ after averaging sorted orders. The full quartet sum is positive.
