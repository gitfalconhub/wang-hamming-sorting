# Sorting six circular runs at every even cutoff and proper radius

**Theorem.** Let $y$ be a binary center with six nonempty circular runs of arbitrary positive lengths, $n$ its length, and $y^*$ the word with the same number of ones followed by the remaining zeros. For every even change cutoff $k$ and every integer $0\le 2d<n$,

$$V_k(y,d)\le V_k(y^*,d),$$

where $V_k$ counts neighbors with at most $k$ ordinary linear changes and Hamming distance at most $d$. Together with the known cases of four or fewer circular runs, this proves sorting at every even cutoff for every center with at most six circular changes. The proof gives an exact polynomial identity in all six unbounded lengths. The numerical part of the certificate consists of 64 finite polynomial equalities. Two independent programs verify them with integer arithmetic. [Wang’s original question and fixed-weight formulation](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint)

## The trace and its coefficients

Write $q$ for mismatches and $t$ for cyclic changes. At input zero and one use respectively $M=\left(\begin{smallmatrix}1&tq\\t&q\end{smallmatrix}\right)$ and $N=\left(\begin{smallmatrix}q&t\\tq&1\end{smallmatrix}\right)$. In a matrix entry the row is the previous candidate bit and the column is its current bit. The trace of the ordered matrix product therefore includes every indexed candidate once. The cyclic change count of a word rounds its linear change count up to an even integer, so summing through each even cutoff recovers the ordinary linear volume.

Let $L_i=1+g_i$ be the six cyclic run lengths with $g_i\ge0$, indexed from zero. Let $T, T^*$ be the two traces for $y,y^*$, and put

$$D(g;t,q)=\frac{T^*-T}{(1-t^2)(1-q)^2},\qquad D_j(g;q)=[t^j]D(g;t,q).$$

Each coefficient of the trace difference at fixed change count is a polynomial symmetric in $q$ about $n/2$ by complementing the candidate. At $q=1$ it vanishes because the candidate family is independent of the center there. Symmetry also gives a vanishing first derivative at one. At $t=1,-1$ the trace counts all words by distance, so the difference is zero. These factors are relatively prime over $\mathbb Q[t,q]$ and monic up to sign, giving $D\in\mathbb Z[t,q]$. Each $D_j$ is symmetric about $(n-2)/2$. In particular

$$[q^d](1-q)D_j(g;q)=V_j(y^*,d)-V_j(y,d)\qquad (j\text{ even}).$$

Also $D_0=0$, since both centers have the same distances to the two constant candidates. The cutoff-two fixed-weight sorting theorem proves that $D_2(g;q)$ has nonnegative first differences through the midpoint for every $g$. Along with its symmetry this says that $D_2$ is a nonnegative symmetric unimodal polynomial. [Kernel-checked cutoff-two theorem](../../../WangSorting/Theorem.lean)

## Six independent recurrences

In the sorted trace, write its two runs as $N^{L_0}N^{L_2}N^{L_4}M^{L_1}M^{L_3}M^{L_5}$, choosing the input bit labeling accordingly. Both the sorted and original product now contain exactly one factor powered by each $L_i$. Both base matrices have characteristic polynomial $x^2-(1+q)x+q(1-t^2)$. Therefore $D$ obeys $D_{h+2}=(1+q)D_{h+1}-q(1-t^2)D_h$ in *each* coordinate $g_i=h$ separately, with the other five fixed.

Define $E(g;t,q)$ to agree with $D$ on $g\in\{0,1\}^6$ and to satisfy $E_{h+2}=(1+q)E_{h+1}-qE_h$ separately in each coordinate. This defines it uniquely. If a coordinate is at least two, its value reduces to smaller total index by the recurrence. For existence one may extend in each coordinate in turn; the operators in different coordinates commute because their coefficients are scalars. Write $E_j=[t^j]E$.

In the generating variable $x_i$ for each coordinate, restoration of the original recurrence multiplies the generating series for $E$ by

$$\prod_{i=0}^{5}\frac1{1-qt^2x_i^2/((1-x_i)(1-qx_i))}.$$

Indeed the original and neutral univariate recurrences have the same numerator $f_0+(f_1-(1+q)f_0)x_i$. Their denominator ratio gives the displayed factor. Apply this separately in the six coordinates. Since $E_0=D_0=0$, taking the coefficients through $t^4$ yields $E_2=D_2$ and

$$D_4(g;q)=E_4(g;q)+q\sum_i\sum_{h=2}^{g_i}U_{h-1}(q)D_2(g-he_i;q),\qquad U_j(q)=1+q+\cdots+q^{j-1},\quad U_0=0.$$

Here $[x^{h-2}]((1-x)(1-qx))^{-1}=U_{h-1}$. Each correction is nonnegative symmetric unimodal about $(n-2)/2$: its two factors have centers $h/2$ and $(n-h-2)/2$. Products of nonnegative symmetric unimodal polynomials add centers and preserve unimodality. This follows by expressing each factor as a nonnegative sum of nested, centered uniform intervals and convolving them.

## A positive formula at degree four

For each of the twelve orientations $(a,b,c,d,e,f)$ of the cyclic tuple of lengths $L$ (six choices of start and two directions), form

$$
\begin{aligned}
P(a,b,c,d,e,f)&=q^2U_2U_{a-1}U_bU_cU_{e-1}U_{d+f},\\
Q(a,b,c,d,e,f)&=qU_2U_{a-1}U_{b+1}U_cU_dU_{e+f}.
\end{aligned}$$

Then the identity is

$$\boxed{\quad E_4(g;q)=U_2U_4\prod_{i=0}^5U_{L_i}+\tfrac12\sum_{\text{12 orientations}}(P+Q).\quad}$$

All twelve orientations are counted with multiplicity, also for periodic tuples. Every summand is a nonnegative product of shifted intervals with center $(n-2)/2$. In $P$ the degree of the interval product before the shift is $n-6$, and in $Q$ it is $n-4$. The initial summand has degree $n-2$. A term with a vanishing interval is identically zero. The identity gives the same symmetry and unimodality for $E_4$ and hence for $D_4$, which proves the cutoff-four case including the central tie at odd length.

**Verification of the identity.** Each variable $g_i$ appears in exactly one interval in every summand, including where two lengths have been combined. The interval identity $U_{h+2}=(1+q)U_{h+1}-qU_h$ holds starting at $h=0$. The boxed expression therefore obeys all six neutral recurrences. On every seed corner the saved checker enumerates every binary candidate, applies the original linear change cutoff, records its ordinary Hamming-distance shell for each center, and takes two cumulative sums of their difference. These are all coefficients of $D_4$ at that corner. Direct comparison verifies the boxed identity at all **64** corners, with **512** coefficients in degrees zero through $n-2$. Recurrence uniqueness then proves it for every nonnegative $g$, without extrapolating any numerical pattern. An independently written verifier also checks the two terminal zeros at every corner, totaling 640 integer equalities. A separate dynamic program reconstructs all 9,672 coefficients on 780 further profiles with the displayed restoration formula and obtains the original word counts. Standard-library proof checker · Independent audit

## Degree six and every higher cutoff

A second short identity supplies the only other nonzero neutral degree above two:

$$\boxed{E_6(g;q)=q^2 U_2^2\sum_{i=0}^5 U_{L_i-1}U_{L_{i+1}-1}\prod_{j\notin\{i,i+1\}}U_{L_j}.}$$

The indices are cyclic modulo six. Every term is symmetric unimodal about $(n-2)/2$, and every coordinate appears in just one interval, establishing its neutral recurrences. The 64 seed-corner checks verify this identity in full and also give $E_8=E_{10}=0$. All odd degrees vanish. At every seed the length is at most twelve, so for any $j\ge12$ its cumulative trace includes the whole cube and has zero difference between the two centers at every radius. Thus $E_j=0$ in these degrees by recurrence uniqueness. In particular the neutral series has only degrees two, four and six.

For completeness, the coefficient of $t^{2r}x^h$ in one of the six restoring factors, for $r>0$ and $h\ge2r$, is

$$q^r[x^{h-2r}]\left(\sum_{v\ge0}U_{v+1}(q)x^v\right)^r.$$

It is a sum of products of $r$ intervals with total formal degree $h-2r$, shifted by $r$, and is therefore nonnegative symmetric unimodal about $h/2$. For $h<2r$ it vanishes, and for $r=0$ only the identity coefficient at $h=0$ occurs. For each restored even degree $k$, combine six such coefficients at shifts $h_i$ with a neutral coefficient of the shorter runs $(g_i-h_i)$. Their centers add to $(n-2)/2$. All neutral coefficients at all degrees have the required nonnegative unimodality: $E_2=D_2$ by cutoff-two sorting, $E_4$ and $E_6$ by the displayed formulas, and all others are zero. Thus $D_k$ is nonnegative symmetric unimodal at **every even cutoff**. Its first difference gives the claimed ordinary word-count inequality at every proper radius.

The standard-library checker tests the seed polynomials at degrees 0, 4, 6, 8, 10 and 12, totaling 3,072 integer coefficient equalities. An independent implementation verified 3,200 equalities in degrees 4, 6, 8, 10 and 12 including the zero tail. The direct-word DP also checks 6,753 proper-radius comparisons over all even cutoffs on selected non-corner profiles. These checks include the two symbolic identities and the required vanishing; the cutoff-two inequality used for the lower degree already has its own general Lean proof. The two independent discovery atoms at degree six have the same adjacent-pair product and respective prefactors $q^2U_3$ and $q^3$. Adding them gives $q^2U_2^2$. Discovery data for degree six · Independent direct-word audit

## Comparison to the constant center

Writing $A,B$ for the two sorted color counts, put $F_0=0,F_1=1$ and $F_{j+2}=(1+q)F_{j+1}-q(1-t^2)F_j$. The sorted-to-constant transfer identity is $T_{\rm const}-T^*=(1-t^2)(1-q)^2F_AF_B$. Each coefficient $[t^{2r}q^u]F_j$ is $\binom{u}{r}\binom{j-1-u}{r}$ within $0\le u<j$ and zero otherwise; this follows by expanding $\sum_{j\ge1}F_jx^{j-1}=((1-x)(1-qx)-qt^2x^2)^{-1}$. The binomial product is symmetric unimodal about $(j-1)/2$ by the consecutive-term ratio. Hence the same centered-product argument proves $V_k(y^*,d)\le V_k(1^n,d)$ at every even cutoff and proper radius. In combination with this six-run theorem it proves the original constant-center comparison for the same family. [Trace derivation](../../four-six-runs.md#from-sorted-centers-to-wangs-constant-center)

## Odd cutoffs averaged over the starting position

Averaging over the $n$ starting positions gives an odd-cutoff consequence. For an even $2\le j\le n$ let $\rho$ rotate a word by one position. At any radius $d$ the count satisfies
$$
\sum_{r=0}^{n-1}V_{j-1}(\rho^r y,d)=(n-j)V_{j-2}(y,d)+jV_j(y,d).
$$
To see this, rotate each candidate back together with the center so the cut is the only varying choice. A candidate with at most $j-2$ cyclic changes qualifies for all $n$ cuts. A candidate with exactly $j$ changes qualifies at its $j$ changed edges. All remaining candidates qualify for none. The two even-cutoff volumes on the right are invariant under cyclic rotation. Applying the six-run theorem to both terms shows that the rotation-averaged odd-cutoff volume of $y$ is at most the corresponding average for $y^*$, and hence at most the odd-cutoff volume of the constant center. In particular, for each fixed odd cutoff and proper radius, at least one starting position of $y$ satisfies Wang’s original comparison. This average leaves individual starting positions open.

The representation was found by a nonnegative linear-program search among dihedrally averaged products of interval polynomials, followed by exact rational reconstruction. Its four initial terms at degree four have weights $1,1,6,6$. The first two combine using $qU_{L-1}+U_{L+1}=(1+q)U_L$. Replaying the certificate only needs `python3.11 -B six_run_atoms.py`. The seed checks are independently reproducible. The Lean proof below establishes the full all-even-cutoff six-run fixed-weight sorting statement. Historical priority has not been established. Four-term discovery data


## A symbolic Lean proof for the original word counts

The independent formal proof works directly with six matrices. For $A_i=U_{L_i}$, $B_i=qU_{L_i-1}$, let $C_6=\prod_i A_i$, $C_5=\sum_i B_i\prod_{j\ne i}A_j$, and $C_4=\sum_i B_iB_{i+1}\prod_{j\notin\{i,i+1\}}A_j$ with cyclic indices. Direct expansion and the transfer characteristic equation give
$$
E=t^2(1+q)^2\left((t^2-1)^2C_4+(1+q)(t^2-1)C_5
 +(1+4q+q^2+t^2(1+q^2))C_6\right).
$$
In degree four, $U_{a}(1+q^b)+U_{b}(1+q^a)=2U_{a+b}$ combines the left and right neighbor terms, giving
$$
E_4=U_2U_4\prod_i U_{L_i}
 +qU_2^2\sum_i U_{L_i-1}U_{L_{i-1}+L_{i+1}}
                   \prod_{j\notin\{i-1,i,i+1\}}U_{L_j}.
$$
This is an alternative to the twelve-orientation formula above. The Lean proof verifies the complete neutral polynomial identity over every commutative ring, lifts it to arbitrary positive run lengths, and applies the proved trace-to-volume theorem. In the signed radius profile, multiplying by an interval amounts to summing a window of consecutive radii. When the window straddles the midpoint, the positive and negative values at reflected radii cancel in pairs. This proves the required sign for all proper radii. The resulting theorem has a kernel audit listing only `propext`, `Classical.choice` and `Quot.sound`. [Neutral identity](../../../WangSorting/SixRunFormalNeutral.lean) · [Reflection argument](../../../WangSorting/SixRunFormalSign.lean) · [Original six-run sorting theorem](../../../WangSorting/SixRunFormalTheorem.lean)

The formal statement `OMA.S_mo_491521.sixCircularRunsEvenCutoff` also compares the actual word with the constant-one center, in precisely the upstream definition of volume. Its hypotheses allow any cyclic starting position. A direct axiom audit lists the same three standard dependencies. [Original constant-center theorem](../../../WangSorting/SixRunFormalOriginal.lean)
