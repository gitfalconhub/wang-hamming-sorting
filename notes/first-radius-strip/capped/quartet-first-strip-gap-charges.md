# Completing the first radius strip by separate gap counts

Let $m=2p\ge8$, let the marked run have length one, and put $d=p+1$. The four-distinct-run slope is strictly positive for every capped profile with $2d<n$, where $n$ is the old length. The argument combines an explicit shell bound for $p\ge14$, a finite certificate for $11\le p\le13$, and the [previous certificate through 20 runs](quartet-first-strip-intervals.md).

Use the [marked-switch and mismatched-shell counts](quartet-first-strip-marked.md) $P,S$. The slope is $(P-S)_{\rm sort}-(P-S)_{\rm alt}$. In the first strip the sorted contribution is at least

$$
G(p)=\frac{p(2p^2+1)}3-2p-\binom{p-1}{2}.
$$

## A polynomial for each gap

For an independent support, enumerate its selected sites cyclically starting with the mark. Its gaps have sizes $g_i\ge2$. Write $s_i=g_i-2$ for the slack in each gap. The $s_i$ changing boundaries are precisely those between successive interior sites of the gap. A boundary switch can use the outgoing or incoming site, with weights $qU_j(q)$ and $U_j(q)$, respectively, for $U_j(q)=1+\cdots+q^{L_j-1}$.

The prohibition on switching twice at a site excludes an incoming choice followed immediately by an outgoing choice in the same gap. Thus legal choices are a prefix of outgoing switches followed by incoming switches. They omit exactly one interior site. For the ordered tuple $I$ of the $s+1$ interior sites of a gap, its polynomial is

$$
B_s(I)=\sum_{k=0}^s q^k\prod_{j\in I\setminus\{I_{k+1}\}} U_j(q).
$$

Different gaps use disjoint sites. A slack-zero gap contains one interior site and contributes $1$. At zero offsets, $B_s$ contains $1+q+\cdots+q^s$ coefficientwise.

For a shell support $D$ of size $p-2$, let $R,L$ be its right and left marked gaps, respectively, with slacks $r,\ell$. Let $A$ denote the product of the ordinary polynomials for the unmarked gaps. Take out the common mismatch weight $q^{1+\sum_{j\in D\setminus\{0\}}L_j}$. Then the shell contributes $A B_r(R)B_\ell(L)$ at residual degree $\delta\le3$.

If $r>0$, the marked switch on the right comes from adding the first site $a$ of $R$ to $D$. The right gap's first changing boundary moves to the mark, arriving matched. Its contribution is

$$
\frac{q^{L_a}}{1-q}A B_{r-1}(R\setminus\{a\})B_\ell(L).
$$

The corresponding left term, when $\ell>0$, is

$$
\frac{q^{L_b+1}}{1-q}A B_r(R) B_{\ell-1}(L\setminus\{b\}),
$$

where $b$ is the last site of $L$. The extra power of $q$ comes from arriving mismatched. This accounts for every marked-switch trajectory with adjacent selected sites. Subtracting the shell gives the local net contribution. Only local length values $1,2,3,4$ matter through degree three. Every larger value has the same truncated $U_j$ as four, and its shifted term is beyond degree three.

For an independent marked-switch support $F$ of size $p-1$, the two extra switches form a pair using the mark and its clockwise or counterclockwise neighbor. The pair has mismatch weight $1$ on the right and $q^2$ on the left after the common mark mismatch. If the clockwise neighbor already belongs to a long gap, choosing it for the pair forces all ordinary changes in that gap to use incoming sites. The counterclockwise case forces outgoing sites. Thus for the two terms, allowing also slack-zero marked gaps, the polynomials after taking out the common mismatch weight are

$$
\frac{A}{1-q}
\left[
  \left(\prod_{j\in R}U_j\right)B_\ell(L)
  +q^{\ell+2}B_r(R)\left(\prod_{j\in L}U_j\right)
\right].
$$

The residual degree here is at most two.

## Local upper bounds

The [checker](check_first_strip_gap_charges.py) expands the formulas using polynomials truncated after degree three, maximizing over lengths $1,2,3,4$ at each interior site. It takes positive parts of all maxima, so a bound ignoring a shell with no marked switches simply uses zero.

The entries below bound the net amount for each indicated shell support in residual degree at most three. The unmarked column lists its positive slacks in any order.

| Right slack | Left slack | Unmarked positive slacks | Upper bound |
| ---: | ---: | :--- | ---: |
| 4 | 0 | none | 4 |
| 3 | 1 | none | 8 |
| 2 | 2 | none | 8 |
| 1 | 3 | none | 7 |
| 0 | 4 | none | 2 |
| 3 | 0 | 1 | 5 |
| 2 | 1 | 1 | 9 |
| 1 | 2 | 1 | 8 |
| 0 | 3 | 1 | 1 |
| 2 | 0 | 2 | 4 |
| 1 | 1 | 2 | 6 |
| 0 | 2 | 2 | 1 |
| 1 | 0 | 3 | 2 |
| 0 | 1 | 3 | 0 |
| 2 | 0 | 1, 1 | 6 |
| 1 | 1 | 1, 1 | 8 |
| 0 | 2 | 1, 1 | 1 |
| 1 | 0 | 1, 2 | 2 |
| 0 | 1 | 1, 2 | 0 |

If exactly one marked gap has slack one and three unmarked gaps have slack one, the [previous right-gap slide](quartet-first-strip-marked.md#remove-the-cubic-number-of-possible-deficits) pays the debt using a distinct shell with both marked gaps short and at least three long gaps. The table omits that type and the cases with both marked gaps short. Put $x=p-4$, the number of unmarked gaps in a shell support. With zero, one, or two positive unmarked slacks the indicated total is

$$
29+36x+19\binom{x}{2}.
$$

The $19$ includes the two ways to place slacks $1,2$ in two selected slots.

## Paying for independent marked-switch supports

Suppose both marked gaps of $F$ are short. Let $A_i=[q^i]A$ for the two ordinary boundaries. The marked-switch count is at most $A_2+2A_1+4$ in residual degree two, at most $A_1+2$ in degree one, and is one in degree zero. Here $A_0=1$. If its two positive slacks are both one, then $A_1\ge2$ and $A_2\ge1$. If it has one slack two, then $A_1,A_2\ge1$.

Delete an internal selected peer to merge its two short gaps into a gap of size four. The shell on the resulting support still has the old factors $A$. It gains a factor $B_2$, which dominates $1+q+q^2$. If the source had residual degree two, all its selected peers had length one, so the new residual degree is three and the shell is at least $A_1+A_2+A_3$. Therefore the source count is at most three times this shell when both old slacks are one, and at most $7/2$ times it when the old slack is two. For degree one the shell residual degree is two or three, giving shell count at least $A_1+A_2$, and $A_1+2\le2(A_1+A_2)$. In degree zero the new shell count is at least one.

For a source with two slack-one gaps choose all selected peers other than the mark, the two selected neighbors of the mark, the second clockwise selected peer, and endpoints of the long gaps. There are at least $p-9$ choices. The resulting support has positive slacks $1,1,2$. It uniquely determines the source, by splitting the only size-four gap into two equal gaps. Its merged gap does not start at the first clockwise selected peer, so it is distinct from the three-long-gap donors of the right-gap slide. Both marked gaps stay short. Dividing the source count equally among the choices pays each charge for $p\ge12$.

For a source with one slack-two gap, exclude the mark, its two selected neighbors, and endpoints of the long gap. There are at least $p-6$ choices. The resulting support has two size-four gaps, both still unmarked. It has at most two sources, since inversion splits one of these two gaps. These destinations have exactly two long gaps, so their shells are separate from the previous assignments. Equal splitting pays the at most two incoming charges for $p\ge13$, since $2\cdot(7/2)/(p-6)\le1$.

For the remaining independent sources, the exact local maxima through degree two are 11 for right slack two, 15 for left slack two, and 14 for two marked slack-one gaps. A single marked slack-one gap with one unmarked slack-one gap has maximum 15 on the right and 19 on the left. There are $p-3$ placements of the unmarked gap in each orientation. Thus the total independent allowance is $34p-62$.

For $p\ge14$, subtracting the two allowances from $G(p)$ gives

$$
70+146v+40\binom v2+4\binom v3,\qquad v=p-14.
$$

It is strictly positive. The large-run part uses the finite local coefficient table together with the shell assignments.

## Certification for 22, 24, and 26 runs

Here use the local bounds before the independent-source assignments. This leaves every shell with short marked gaps available for the right-gap slide. A known nonunit in a support lowers the largest possible residual degree by at least one. If $u$ of a support's selected peers are known nonunit, use its largest local bound up to degree $2-u$ for an independent marked-switch support and $3-u$ for a shell support. Negative degrees contribute zero. In the shell cases the local maxima are zero already through degree one. Every bound decreases weakly when adding known nonunits.

It suffices to consider profiles with seven or more nonunits by the [certificate with at most six longer peers](quartet-first-strip-sparse.md). In particular, we can choose seven nonunit sites and use only their information. The checker traverses the choices in increasing site order as a prefix tree. If the sum of the bounds at a prefix is already below $G(p)$, the subtree is certified because its upper bound can only decrease. All branches close before seven sites are needed.

| Half-run count $p$ | Nodes checked | Maximum prefix size | Least positive margin on a terminal branch |
| ---: | ---: | ---: | ---: |
| 11 | 466 | 5 | 1 |
| 12 | 432 | 4 | 20 |
| 13 | 460 | 4 | 10 |

This proves the sign for every eligible first-strip profile, via the existing certificates for smaller half-run counts and the large-run argument above. A separate exact replay compares the gap polynomials with literal four-switch counts on 36 profiles.

The [arithmetic Lean file](QuartetFirstStripGapCharges.lean) checks the charged-count inequalities, reserve, and the three prefix trees using the displayed local budgets. The prefix certificates use kernel reduction with only propositional extensionality. The local table has a separate exact replay, and the gap-to-transfer bridge is written mathematics. The complete cutoff-four theorem has additional radius ranges and an end-to-end word-count bridge.

## The cutoff-four volume comparison in this strip

For a positive circular run profile with $m=2p$, $d=p+1$, and $2d<n$, the sharp cap reduces the absolute comparison to lengths one and two. In such a profile there are at least three doubled runs. If there are exactly three, $n=2d+1$ and the original and sorted volumes agree by complement pairing. With more than three, shorten any doubled run to a singleton. The shortened profile still has proper radius, and all its peer lengths are at most two. The [distinct-transition reduction](distinct-transition-reduction.md) makes the four-distinct-run sign proved above sufficient for the full cutoff-four singleton-growth comparison. Induct on the number of doubles from the midpoint case. This proves the absolute fixed-weight sorting comparison throughout the first strip, including higher run lengths via the sharp cap. Lean verifies the induction and the exact word-volume reduction from binary-length singleton growth. [Lean bridge](../lean/FirstStripBridge.lean)

The same-weight sorted center has at most two marked edges on the circle. The existing two-interval comparison bounds its volume by the constant center's. Hence Wang's original constant-center inequality follows at cutoff four throughout this strip as well. [Two-interval comparison](../background/two-arcs.md)
