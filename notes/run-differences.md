# A finite-difference test for sorting at a fixed radius

Fix an even change cutoff $k$ and a Hamming radius $d$. A candidate word differs from the center in at most $d$ bits. Each flip changes at most two cyclic edges, so a center with more than $k+2d$ cyclic changes has zero volume. For the remaining nonconstant centers, record the lengths of the alternating runs around the circle. Their number is at most $k+2d$.

The two matrices for a center bit track candidate changes with $t$ and Hamming mismatches with $q$:
$$M=\begin{pmatrix}1&tq\\t&q\end{pmatrix},\qquad N=\begin{pmatrix}q&t\\tq&1\end{pmatrix}.$$
For either matrix $X$, one more bit in a run multiplies by $X$. A forward difference in that run replaces $X^L$ by $X^L(X-I)$. Direct multiplication gives $X(X-I)=q(X-(1-t^2)I)$. The factors here are polynomials in the same matrix and commute. For $s\le L$ this gives
$$\Delta^s X^L=X^L(X-I)^s=q^s X^{L-s}(X-(1-t^2)I)^s.$$
Lean checks the identity for both matrices over every commutative ring. [Matrix proof](../WangSorting/RunDifferences.lean)

Lean checks the trace-to-volume identity for every nonempty word, every even cutoff $k$ and every radius $d$. Taking the trace of the product for all runs counts each indexed candidate once, weighted by its cyclic changes and Hamming distance. The cyclic and ordinary linear cutoff tests agree. Summing the coefficients whose $q$-degree is at most $d$ and whose $t$-degree is at most $k$ therefore gives Wang’s original word volume. The theorem accepts any ordered list of bit-and-length pairs. [Trace and run powers](../WangSorting/TraceBridge.lean)

Now fix short run lengths exactly and start each remaining run at length $d+1$. Allow independent nonnegative extensions $h_i$ in these longer runs. Every mixed forward difference of total order $d+1$ in their lengths carries a factor $q^{d+1}$, even though matrices for different bits need not commute. The factor simply comes out of each individual run in the ordered product. The same is true at the sorted center: all extensions for a given bit lengthen its one block, whose base length is at least $d+1$ whenever an extension of that bit is allowed.

It follows that the sorted-minus-original gap on this family is exactly
$$
  \sum_{|\alpha|\le d} (\Delta^\alpha\operatorname{gap})(0)
                      \prod_i {h_i\choose\alpha_i}.
$$
This is the forward-difference formula in each integer variable. Higher total orders vanish. If every displayed coefficient is nonnegative, the gap is nonnegative for **every** choice of the extensions. Each coefficient only needs finitely many ordinary word counts as input. A negative coefficient makes this particular test inconclusive. It does not imply a negative gap. When the capped length fails $2d<n$, one can restrict to proper lengths by taking the finitely many minimal extension vectors that reach length $2d+1$ as new bases.

This gives a sufficient certificate for each run pattern at fixed $k,d$. It leaves the signs of these coefficients, or the signs of their sums, to be proved. No uniform sign assertion over all cutoffs and radii is assumed.

## An exact extension formula at cutoff four

At cutoff four the sign of a long-run extension follows from the verified cutoff-two theorem. For a center $y$, let $D_k(y,d)=V_k(y^*,d)-V_k(y,d)$, where $y^*$ has all of the ones first. If $y'$ extends any one run of $y$ by one bit and that run already has length $L\ge d+1$, then
$$
D_4(y',d)-D_4(y,d)=\sum_{j=0}^{d-1}D_2(y,j).
$$
For a proper radius every summand is nonnegative. At $d=0$ the sum is empty and the identity still holds.

To prove the formula, vary the chosen run length through $L=0,1,2,\dots$. For each $L$ let $T_L(t,q)$ be the sorted transfer trace minus the original transfer trace. The sorted block of the chosen color has a fixed additional length, so both products, and therefore their difference, satisfy
$$T_{L+2}=(1+q)T_{L+1}-q(1-t^2)T_L.$$
This follows from the common characteristic polynomial of the two transfer matrices. At $L=0$ dropping a factor uses $X^0=I$. The coefficient of $t^0$ in $T_L$ vanishes because the two constant candidate words give the same distances for centers of equal weight. Their traces agree also for the empty word if it occurs. Put $A_L=[t^2]T_L$ and $B_L=[t^4]T_L$, and write $\delta C_L=C_{L+1}-C_L$. Comparing coefficients gives
$$\delta A_{L+1}=q\delta A_L,\qquad
\delta B_{L+1}=q\delta B_L+qA_L.$$
In particular $\delta A_L=q^L\delta A_0$. For $R_L=(1-q)\delta B_L-qA_L$ the same equations give $R_{L+1}=qR_L-q^{L+1}\delta A_0$ and hence
$$R_L=q^L(R_0-L\,\delta A_0).$$
When $L\ge d+1$, coefficients through degree $d$ of $\delta A_L$ and $R_L$ vanish. Thus through that degree $\delta(A_L+B_L)=qA_L/(1-q)$. Summing its coefficients through $d$ gives the displayed formula, because the coefficients of $A_L$ through any $j$ sum to $D_2(y,j)$. [Cutoff-two theorem](../WangSorting/Theorem.lean)

**Lean verification in original words.** Let $Y_L=u b^L v$ for arbitrary fixed bit lists $u,v$ and a bit $b$. For every even $k\ge0$ and all $L,d\ge0$, `gap_step_all` checks the radius recurrence
$$
D_{k+2}(Y_{L+2},d+1)-D_{k+2}(Y_{L+1},d+1)
=D_{k+2}(Y_{L+1},d)-D_{k+2}(Y_L,d)+D_k(Y_L,d).
$$
It includes the empty $Y_0$ and requires no proper-radius assumption. For $L\ge d+1$ and $2d<|Y_L|$, `stable_cutoff_two` checks that the cutoff-two gap is unchanged by the extension at radius $d$. Under those same hypotheses, `exact_cutoff_four` checks the displayed sum of all lower-radius cutoff-two gaps at $Y_L$. The proof iterates the radius recurrence and uses cutoff-two stability to express every summand at this same word. Finally `monotone_cutoff_four` proves the cutoff-four gap is nondecreasing, using the fixed-weight cutoff-two inequality for each summand. All statements use ordinary linear-cutoff volumes at the original and sorted words. [Lean recurrence, exact gain and monotonicity](../WangSorting/LongRun.lean)

**A finite reduction for the full cutoff-four problem at each radius.** To prove sorting for every length at a given $d$, it suffices to prove the original comparison on proper centers with at most $4+2d$ circular changes and all run lengths at most $d+1$, together with the constant centers, for which the counts agree. In particular checking all lengths through $(4+2d)(d+1)$ at that radius suffices. Indeed, greater change counts give zero volume. For the remaining words, repeatedly shorten a run longer than $d+1$. As long as the shortened center has proper radius, the extension identity shows that its gap is a lower bound for the previous gap. If the process reaches length $2d+1$, every center has the same volume: pairing a candidate with its bitwise complement places exactly one of the two inside the ball. Otherwise it reaches a capped center. The two-run and constant cases also follow by rotation. This is an equivalence at each fixed $d$ and a uniform reduction for all $d$; the bounded-length inequalities as $d$ varies remain open.

## Cancellation of the highest candidate-run degree

There is also a combinatorial reason for the affine gap at cutoff four. More generally, let $k=2r>0$. On a run of length at least $d+1$, every mask of at most $d$ flips leaves at least one site unchanged. Record its flipped prefix, flipped suffix, and the ordered lengths of its $j$ interior flipped blocks, requiring at least one unflipped site on either side of each interior block. If the total number of flips in this run is $e$, distributing the unflipped sites over the $j+1$ positive gaps gives $\binom{L-e-1}{j}$ placements. For $j=0$ there is one placement. Each interior block costs two distinct changes in the candidate, so the total number of such blocks in the variable runs is at most $r$. All the other changes depend only on the fixed pattern. This bounds the polynomial degree of each of the two volumes by $\min(r,d)$.

For a mixed difference of order exactly $r$, only patterns with exactly $r$ interior blocks in the variable runs contribute. Those blocks use the whole change budget. The candidate is therefore a single baseline color $c$ everywhere outside the blocks, and is the opposite color inside them. In particular all variable runs containing one of these blocks have color $c$. If a variable run has the opposite color then its more than $d$ bits make such a candidate impossible. Every center bit of the opposite color elsewhere is a forced mismatch. If their number is $w$, the $r$ positive block lengths must have sum at most $d-w$. For each ordered choice of those lengths the highest difference of the placement product is one; the binomial-basis difference order specifies how many blocks belong to each active run. Consequently the top difference is $\binom{d-w}{r}$ when the active variables have one color and $d-w\ge r$, and zero otherwise.

At the sorted center all extensions of a color lengthen one run. The same forced mismatch count and the same ordered length choices give exactly the same order-$r$ coefficient; the $r$-th difference of the combined placement binomial is still one. Thus the top degree cancels in the fixed-weight gap, leaving degree at most $r-1$. This includes cases where both volumes have a positive top term. [Original-word difference checks](../checks/run_differences.cpp)

The Lean sources check the transfer-matrix identities and the trace interpretation against the original volume. The placement argument in this section is a written proof.
