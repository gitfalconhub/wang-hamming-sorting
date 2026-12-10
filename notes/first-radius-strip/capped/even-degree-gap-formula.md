# Gap formula for arbitrary radii and pure even change degrees

Take an alternating cyclic profile with $2p$ run factors, with the marked run of length one. The pure transfer permits zero or one switch per run factor. Let $P_{2s}$ count contributions entering the ball when the marked run grows by one and contains a switch. Let $S_{2s}$ count old words on the distance shell that leave the ball because the marked run was mismatched and unswitched. Both terms specify exactly $2s$ switches in distinct factors. Use $1\le s\le p-2$, so the independent supports below have distinct marked gaps.

The marked increment in the alternating order is $P_{2s}-S_{2s}$ at a fixed radius $d$. To classify its terms, pin each switched peer at its matching endpoint, and pin the switched mark at its mismatching endpoint. An unswitched site is pinned at its sole phase. Let $F$ be the set of sites whose pin is mismatched. It contains the mark for both terms. The effective center is the original run-color sequence flipped exactly on $F$.

Write $f=|F|$, and let $e$ be the number of cyclic edges with both ends in $F$. A differing effective boundary occurs when the two flip statuses agree, so there are $h=2(p-f+e)$ differing boundaries. Each such boundary forces one switch, and an equal boundary takes zero or two. Among forced switches $e$ are flipped, one on each flipped-to-flipped edge. Each pair on an equal boundary has one flipped switch since its two flip statuses differ. The total number of flipped switches is therefore

$$
e+\frac{2s-h}{2}=f-p+s.
$$

It is zero for the shell and one for the marked-switch term. Consequently

| Type | Support size | Adjacent flipped edges | How switches occur |
| --- | ---: | ---: | --- |
| Shell | $p-s$ | $0$ | Every switch is forced by an effective boundary |
| Independent marked switch | $p-s+1$ | $0$ | There is one extra pair next to the mark |
| Adjacent marked switch | $p-s+1$ | $1$ | All switches are forced, including the switch on the mark's unique adjacent flipped edge |

The flipped-to-flipped edge in the third case must meet the mark, since the mark is the unique flipped switch. Its other endpoint can be deleted to give an independent shell support $D$. This deletion is a way of grouping expressions and makes sense at any radius.

For an independent support, all gaps between consecutive selected sites are at least two. The slack of a gap is its size minus two. The [gap polynomial](quartet-first-strip-gap-charges.md#a-polynomial-for-each-gap) $B_j$ accounts for the $j$ effective boundaries in a gap of slack $j$, with the same omitted-interior-site formula at any $j$. A shell support has total slack $2s$. An independent marked-switch support has total slack $2s-2$.

Write $R,L$ for the right and left marked gaps of any independent support, and $r,\ell$ for their slacks. Write $A$ for the product of polynomials on its other gaps. Remove the common mismatch monomial of degree $W=1+\sum_{i\in F\setminus\{0\}}L_i$ for independent marked supports or $W=1+\sum_{i\in D\setminus\{0\}}L_i$ for shell supports. Extract the coefficient at degree $d-W$ in each expression. The shell expression is $AB_r(R)B_\ell(L)$; the two marked-switch expressions grouped with this shell are

$$
\frac{q^{L_a}A B_{r-1}(R\setminus\{a\})B_\ell(L)}{1-q}
\quad\text{and}\quad
\frac{q^{L_b+1}A B_r(R)B_{\ell-1}(L\setminus\{b\})}{1-q},
$$

with $a$ the first interior site on the right and $b$ the last on the left. The terms are present for $r>0$ and $\ell>0$, respectively. Coefficients at negative degrees are zero.

For an independent marked-switch support, the expression is

$$
\frac{A}{1-q}
\left[
  \left(\prod_{j\in R}U_j\right)B_\ell(L)
  +q^{\ell+2}B_r(R)\left(\prod_{j\in L}U_j\right)
\right].
$$

The fixed pair consumes the interior endpoint closest to the mark, so all other changes within its gap use the other ends. The $1/(1-q)$ factors convert exact mismatches to cumulative counts for the ball. The shell is an exact-distance term.

The identity also gives a length reduction when $d=p+t$. The largest residual degree is $t+s-1$ for an independent marked-switch support and $t+s$ for a shell support. Replacing all unmarked lengths greater than $t+s+2$ by $t+s+2$ preserves the entire alternating $P_{2s}-S_{2s}$ calculation. For selected sites, such a length by itself exceeds the available excess above the minimum support weight, making the contribution vanish at both lengths. For interior sites, $U_L$ and $q^L$ agree through the largest residual degree after clipping. This step controls the alternating contributions. The sorted part requires its own calculation.

## Positive kernels for the normalized sorted-minus-alternating coefficients

Independently of the gap formula, the [reciprocity and commutation arguments for the normalized subset traces](quartet-five-layers.md#the-normalized-traces) extend to degree $2s$. Write $R_{J,2s}$ for the difference of the normalized degree-$2s$ traces at a fixed peer subset $J$, with the separated marked factor $-q$ included.

Each of the $2s$ off-diagonal factors satisfies $q O_b(1/q)=O_b(q)^{\mathsf T}$. The diagonal pins stay fixed. Taking the transpose reverses the order, and conjugation by $I+(1-q)tJ_{\mathrm{swap}}$ preserves the reverse product trace because each normalized factor is affine in the corresponding one-letter transfer. Here $J_{\mathrm{swap}}$ exchanges the two phases. Thus $R_{J,2s}(q)=q^{2s+2}R_{J,2s}(1/q)$. Every term has degree from one to $2s+1$. At $q=-1$ the two possible factors again sum to the identity and commute, giving $R_{J,2s}(-1)=0$.

The polynomial $R_{J,2s}(q)/q$ is reciprocal in degree $2s$, and it and its derivative vanish at $-1$. The derivative claim follows by differentiating the reciprocity relation at $-1$. Dividing by the monic factor $(1+q)^2$ gives an integer reciprocal polynomial of degree at most $2s-2$. The polynomials

$$
q^j(1-q)^{2(s-1-j)},\qquad 0\le j<s,
$$

are an integer basis for this reciprocal space. Each starts at degree $j$ with leading coefficient one. Successively canceling these first $s$ coefficients determines the expansion, and reciprocity then gives the remaining coefficients. In particular there exist integers $b_j$ such that

$$
\frac{R_{J,2s}(q)}{(1-q)^{2s}}
  =\sum_{0\le j<s} b_j\,\frac{q^{j+1}(1+q)^2}{(1-q)^{2(j+1)}}.
$$

Every kernel in this sum has nonnegative coefficients at all radii. At $s=2$ it gives the linear and cubic kernels used above. For larger $s$ this reduces the number of independent mismatch coefficients, with the signs of the $b_j$ still to be compared.

The [exact replay](check_even_degree_gap_formula.py) checks 270 basis identities and 72 alternating gap calculations and clipping identities against direct transfers, through change degree eight.

## A next-strip obstruction for the original donor slide

At degree four, consider the sole marked slack-one gap with the three other positive slacks all one. For $\delta=4$, the right debt is bounded by

$$
[q^4](q^2/(1-q)-1)A,
$$

and the left debt by $[q^4](q^2/(1-q)-1-q)A$. Here the three factors of $A$ are each $U+qU$. Increasing the length at the marked near endpoint lowers its debt coefficientwise, as does increasing the length at the marked far endpoint. Thus these bounds use the two marked interior lengths equal to one.

For each factor of $A$, a term of degree at least two contributes nonpositively to either objective. At degree two this follows since the product of the other two factors has degree-two coefficient at least one. At higher degrees the desired coefficient is already nonpositive term by term. We can therefore reduce to $A=\prod_{i=1}^3(1+a_iq)$, with $1\le a_i\le2$. The right objective is $1+\sum a_i+\sum_{i<j}a_ia_j$; the left subtracts $a_1a_2a_3$. Both are increasing in each input on this range. The maxima at $a_1=a_2=a_3=2$ are 19 and 11.

For a literal example of a right debt, let $p=8,d=10$, and choose the sixteen run lengths to be one except $L_{13}=6$, using zero-based labels. The old length is 21 and every run length is at most the radius. For $D=\{0,3,6,9,12,14\}$ the gaps are $3,3,3,3,2,2$, and the residual degree is four. The gap factors give $P=8$ and $S=1$. Moving the first clockwise flipped site from 3 to 2 gives a donor shell with coefficient only 1 at degree four, since its positive slacks are $2,1,1$ and every switch offset there is zero. The first-strip slide leaves a debt of six on this example.
