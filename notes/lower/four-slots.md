# Four blocks of extras at radius $p+E-2$

Part of [the all-orders proof](README.md). The question is the fixed-weight comparison in [Wang's Remark 4](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint). This result concerns the change in that comparison under one specific operation.

## Statement and verification level

For a binary center $y$ let $V(y,d)$ count binary words of length $|y|$ within Hamming distance $d$ with at most four linear changes. Put $G(y,d)=V(1^{|y|_1}0^{|y|_0},d)-V(y,d)$. Take a core $B$ starting and ending with one, with $p\ge3$ one-runs, and put $E=|B|-(2p-1)$. Double any singleton run in $B$ to form $B'$. Set
$$
 N=E+1,\quad d=p+E-2=p+N-3,\quad M\ge1,\quad
 m=M-(N-3)\ge0.
$$
Thus $|B|+M=2d+1+m$. Delete one site of each run in $B'$ to obtain the $N$ extra bits in their original order. Assume that **at least six runs of $B'$ have length at least two**, and that merging consecutive equal extra bits gives **1010 or 0101**. Both copied colors are allowed, including at an end of the core.

For $D=B,B'$ let $F(D)$ count prefixes $x$ of length $|D|$ starting and ending with zero, with exactly four changes and $d<\mathrm{dist}(x,D)<|D|+M-d$. Write
$$
 g=G(B'0^M,d)-G(B0^M,d),\qquad H=g-F(B')+F(B).
$$
The following is a **computer-assisted proof** for unbounded core length, padding, run count and run lengths under the stated hypotheses.
$$
g\ \ge\ H\ \ge\
\begin{cases}
108&m=0,\\
140&m=1,\\
160&m=2,\\
180+6(m-3)&m\ge3 .
\end{cases}
$$
The 108 bound is attained for $H$. Sharpness for $g$ is a different question. The mathematical reduction and finite coefficient computation below are needed for the general result. [Lean](../../WangSorting/Lower/FourSlotProofs.lean) proves three arithmetic steps and three fixed-core families in ordinary counts for all admissible paddings. The full reduction and coefficient certificate have not been verified in Lean.

Reversal of the core is allowed. For a binary word, having at most four linear changes is equivalent to having at most four circular changes, since closing the circle adds one exactly when the linear count is odd. Reversal and a rotation that restores the zero padding preserve $V$ and the weight. Reversing the prefix preserves $F$. Work henceforth with extras $1^X0^L1^Y0^R$, all four lengths positive.

## 1. Exact expression with the four-change term removed

Copying the marked candidate bit injects the old prefixes counted by $F$ into the new ones. The distance increases by zero or one and the strict upper endpoint increases by one. This proves $g\ge H$.

Use the [signed shell table](lower-radius.md#how-the-fees-change) from [LowerRadiusLedger.signed_gap](../../WangSorting/Lower/LowerRadiusLedger.lean). Rank means the number of linear changes of the candidate on the core. On alternating representatives a candidate of rank at most three scores at most $p+1$ mismatches, and one of rank at most one scores at most $p$. For rank two with endpoints 11 the bound is $p$, since a single interval is reversed from the all-one word. A candidate of rank at most two must agree with at least one of the four blocks' extra sites, since mismatching all would force three changes. Thus the new bounds for ranks one, two with endpoints 11, two with endpoints 00 and three are respectively $d+2,d+2,d+3,d+4$. Copying a candidate gives the same upper bounds for the old word, and its rank-three score is at most $d+3$ by the count of extras. The rank-two 11 fee therefore vanishes. Both cores have at most $d+1$ ones and at most $d$ zeros.

Let $T$ count subsequences 101 in $B$. Let $A_j$ and $B_j$ count rank-two 00 and rank-three prefixes at distance $d+j$ respectively. Let $D$ count rank-one prefixes at distance $d+2$. Both orientations are included for odd ranks. Use primes for the doubled core. Write $I=[m\ge1], J=[m\ge2], K=[m\ge3]$. Summing the table gives
$$
\begin{aligned}
H={}&4T'+4m(T'-T)-C-R_3-P+M(D'-ID),\\
C={}&M A'_1+(M+2+IM)A'_2+(M+3+I(M+2)+JM)A'_3\\
&-IM A_1-(I(M+2)+JM)A_2-(I(M+3)+J(M+2)+KM)A_3,\\
R_3={}&B'_2+(1+I)B'_3+(1+I+J)B'_4-I B_2-(I+J)B_3.
\end{aligned}
$$
The net grouped charge, including the constant prefix refund, is
$$
P=\begin{cases}
0& L+R\ge3,\\
M+p & L+R=2,\ \text{zero copied and }m\ge1,\\
(p+1)M+\binom{p+1}2&\text{otherwise}.
\end{cases}
$$
Indeed $L+R=2$ gives $d+1$ ones and $p+1$ zeros in $B'$. Its grouped fee less the constant refund is $\binom{M+p+1}2-\binom M2$. Only when copying a zero and $m\ge1$ does the old core also pay, with $p$ zeros and refund-adjusted fee $Mp+\binom p2$. This step precedes all interpolation. For fixed core and mark, $H$ is affine in $m$ from 3 onward. It suffices to bound the five coordinates
$$
 \big(H(0),H(1),H(2),H(3),H(4)-H(3)\big).
$$

## 2. An expansion in freely inserted 01 pairs

Represent each one-run by its first bit and each zero-run by its last. The doubled core is an initial 1, the $N$ extras, and $p-1$ copies of 01 interleaved among them. Call each copy of 01 a pair. The old core deletes exactly the marked extra, leaving all the representatives. For fixed extra bits, pairs can occur in any of the $N+1$ gaps, including the ends.

Partition the sequence of nonunit runs of $B'$ into six consecutive nonempty chunks of like color, keeping the marked run alone in its chunk. Start with four color blocks, make at most two cuts to isolate the mark, then subdivide as needed using the hypothesis of at least six nonunit runs. The marked chunk has one extra. Require a pair at each of the two same-color chunk boundaries, at the middle $0\to1$ interface, and after the final zero. These four mandatory pairs exist in the representation. The $1\to0$ interfaces need no pair. Further pairs are optional in every gap. The mandatory pairs keep adjacent same-color chunks in different runs and the mark isolated as a single extra of its run. Thus every original configuration is covered, and arbitrary optional insertions yield legal configurations. If $q_j$ is the optional count in gap $j$, then $p=5+\sum q_j$. In a gap with a mandatory pair place that pair last by convention.

For a prefix, an optional pair is active when there is a change entering the pair or on its internal edge. Removing an inactive pair preserves rank and endpoints and decreases both score and $d$ by one. Inserting it back with the inherited candidate bit is unique. This also works next to the deleted extra in the old core, where we keep the original gap labels. For $T$ an optional pair is active if selected at least once. The result is an expansion in
$$
  \prod_j\binom{q_j}{\alpha_j}.
$$
The coefficient counts the same objects with only $\alpha_j$ optional pairs in each gap, all required to be active. Positions of the active pairs among the optional pairs are the binomial choices. Mandatory pairs have no activity requirement. The charge $P$ is a polynomial of degree at most two in $p$, so its coefficients are its ordinary forward differences at $p=5$. The table has no other dependence on the $q_j$ outside the counted objects. All surviving ranks are at most three, and triples select only three sites. Consequently the total degree in optional pairs is at most three.

## 3. Paying for all cubic coefficients

Suppose exactly three optional pairs are active. For each of $T,T'$ exactly one choice uses all three pairs to spell 101. The triple term contributes 4, with slope zero. The only possible opposing term is rank three. Each active pair has exactly one change and there are no other changes. In particular the candidate never changes entering an extra. For either starting bit its values on the extras are determined, and the other orientation complements them.

For a fixed orientation let $v$ be the number of agreements on the doubled extras. Each of the three changes has one placement giving the larger representative score and one losing a single mismatch, independently. The doubled score is $d+4-v-j$ for $j$ inferior placements, as follows also from the loss count below. The numbers at distance at least $d+2$ for $v=0,1,2,\ge3$ are $7,4,1,0$. Each costs at most one net unit. In fact deletion of the marked extra leaves the same three active changes and gives an injective map to old candidates, since there was no change entering the deleted site. A new distance $d+i$ incurs $\min(m+1,(i-1)_+)$, with old refund at least $\min(m,(i-2)_+)$. The difference is at most one. The rank-three weights are constant for $m\ge3$, so the slope coefficient is zero.

The two agreement counts sum to $N\ge6$. Hence the combined cost is at most 7, at most 4 when both counts are positive, and at most 1 when both are at least two. Perfect mismatch requires one active pair at each of the three color interfaces. Denote the optional counts at those interfaces in order by $a,b,c$. The only potentially negative cubic contribution is bounded below by $-3abc$. Two activations at the first or last interface and one at the middle give values 0011 or 1100 on the four blocks. Each orientation has at least two agreements. Those two coefficients are at least 3.

Reserve two units from each of the quadratic coefficients for $ab$ and $bc$, separately in the first four coordinates. The sum of the reserved terms and the three cubic terms in question is bounded below by
$$
 -3abc+3b\left(\binom a2+\binom c2\right)+2b(a+c)
 =\frac b2\left(3(a-c)^2+a+c\right)\ge0.
$$
All other cubic terms are nonnegative. The slope needs no reserve. The Lean lemmas three_pairs and compensate check the numerical orientation bound and this last inequality.

## 4. Why a finite computation suffices at degrees zero through two

For total activity $k\le2$ remove the unselected optional pairs. Each distinct active gap interior to an unmarked chunk splits that chunk into two segments. A repeated activation there splits only once. Thus there are $6+h\le8$ constant segments for $h$ distinct interior gaps, one marked segment of length one. There are $\binom53=10$ assignments of six chunks to four ordered colors and six choices of mark. For each such choice the placement counts are

| $k$ | Placement count per choice | Reason |
|---|---:|---|
| 0 | 1 | no active pairs |
| 1 | $7+5$ | boundary (including ends) or interior of an unmarked chunk |
| 2 | $28+40+15$ | two boundaries with repetition, one split and any of eight boundaries, or two ordered splits distributed over five chunks |

For two splits in the same chunk, their order along the chunk fixes the three resulting segments. Positive segment lengths parametrize interior positions. The following argument avoids any upper bound on those lengths.

Fix each unmarked segment length to $1,2,3$ or $4+x$ with its own integer $x\ge0$. Every contributing prefix of rank $r\le3$ has at most three extra agreements, since the representative score is at most $p+1$ and the required score at least $d+1$. In a free segment there is at least one mismatching piece. Fix the candidate piece pattern, including endpoint bits and the lengths of the agreeing pieces, of total length $v\le3$. If there are $c\ge1$ mismatching pieces, the allocations of their lengths number
$$
  \binom{3+x-v}{c-1}.
$$
This gives zero when there is insufficient length. Varying only mismatching lengths preserves the score relative to $d$. Each additional mismatching piece beyond the first needs two internal changes disjoint from the changes on the $k$ active pairs. The total polynomial degree in the free lengths is at most $\lfloor(r-k)/2\rfloor$ for the prefix counts. Rows of rank one or two can add one degree through $M$, and rank three adds none. A 101 triple can use at most one site of each constant segment and has at most $3-k$ sites left after activating the required pairs. The grouped branch is fixed on the entire domain, since a free zero segment already has length at least four. Its $k$th difference in $p$ also has degree at most $3-k$ in the free lengths. Thus each coordinate has total degree at most $3-k$.

For each domain the program takes all forward differences at zero of total order at most $3-k$, including repeated variables. These are exactly the coefficients in the multivariate binomial basis, whose values on nonnegative integer inputs are nonnegative. The two reserved units are removed before this test. There is no extrapolation assumption about the observed signs.

## 5. Computation and independent checks

[The C++ certificate](../../checks/lower/slot_sweep.cpp) processes extras and pairs in order. For a candidate with initial bit $b$, let $u$ be its number of downward changes. Count a loss for each agreement on an extra, each downward change entering an extra or a pair, and each upward change inside a pair. Then for $N_*$ extras the mismatch count is
$$
  p-b+N_*+u-\text{losses}.
$$
Indeed an initial 1 contributes $1-b$ mismatches, a pair contributes one plus its internal downward changes minus its internal upward changes, and an extra contributes one minus its agreement. Here $u-b=1$ for rank three and rank-two 00, and zero for rank one. This explains the array extraction for both $N_*=N$ and $N_*=N-1$. Pair transitions with one change have losses zero or one, and two changes have loss zero starting at zero or two starting at one. Forced pairs omit the unchanged case. The triple recurrence keeps counts for the empty subsequence, 1, 10, and 101, retaining only the new contributions on forced pairs.

Losses above three can be discarded because all increments are nonnegative. The shared checker uses unsigned 24-bit packed digits. The reduced orders retain losses through three for the charged terms. On coefficient nodes $N\le1+4(5+h)+(3-k)\le30$, and on the additional test inputs $N\le50$. Including $p\le7$ gives prefix length at most 63. At fixed rank through three and terminal bit there are at most $\binom{62}3=37,820$ candidates, so no digit can carry into the next. The small integer table operations fit signed 32 bits even bounding each count by twice that value and $M\le52$. Triple and difference arithmetic uses signed 64 bits. Assertions are required.

Recorded results give the following minima at the origins after reserving the quadratic terms. All higher length coefficients are nonnegative.

| $k$ | Shapes | Length domains | Domains with $L+R=2$ | Coefficient vectors | Minima for widths 0, 1, 2, 3 and slope |
|---|---:|---:|---:|---:|---|
| 0 | 60 | 61,440 | 2,304 | 416,640 | 108, 140, 160, 180, 6 |
| 1 | 720 | 1,658,880 | 49,920 | 7,841,280 | 46, 52, 54, 55, 0 |
| 2 | 4,980 | 26,296,320 | 654,336 | 68,997,120 | 3, 3, 3, 3, 0 |

In total there were 77,255,040 five-coordinate vectors and zero negative entries. The constant term in the optional pairs supplies the stated lower bounds. The higher terms after compensation cannot lower them. Affinity in $m$ completes the argument.

[An independent Python check](../../checks/lower/ordinary.py) computes ordinary word volumes at seven widths, subtracts the literal rank-four 00 prefix count in the open interval, and replaces forced pairs by inclusion and exclusion of ordinary pairs. It uses neither the fee table nor the loss recurrence. It matched two additional predictions per shape, 11,520 total, including 828 grouped exceptions with a copied one and 492 with a copied zero. This is a separate test of the reduction and arithmetic, not a second run of all the coefficients.

The [ordinary checker](../../checks/lower/ordinary.py) verifies these examples. At $d=8,M=3$ each old volume pair (actual, grouped) is $(2517,2517)$.

| Old core | Copied site, one-based | $P$ | $H$ | $g$ |
|---|---:|---:|---:|---:|
| 10011001001001 | 1 | 0 | 130 | 378 |
| 11011001101101 | 13 | 33 | 114 | 351 |
| 10110011011001 | 1 | 33 | 114 | 351 |
| 10110110011001 | 1 | 33 | 108 | 355 |

For the first row $g=304+248+6-120-60$. For the last one the doubled volumes are $(2478,2833)$, giving $H=344+6-154-55-33=108$ and $F(B')-F(B)=247$. At $M=4$ the net grouped charges for the two copied colors in rows two and three separate into 9 and 39.

The first three rows have [end-to-end Lean proofs](../../WangSorting/Lower/FourSlotProofs.lean) of $g\ge378,351,351$ respectively for all $M\ge3$ at radius eight. These use ordinary packed counts at $M=3,\ldots,8$ and [the existing padding transfer](../../WangSorting/Lower/LowerRadiusTransfer.lean).

[Reproduction instructions](README.md#reproduction) · [Three blocks](three-slots.md) · [One and two blocks](short-full.md)
