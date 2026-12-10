# A piecewise cubic formula for the neutral singleton slope

At cutoff four the exact transfer recurrence splits the sorted-minus-original volume gap into a neutral term and a run restoration term. The latter has a nonnegative slope when a length-one run grows to two, by the [cutoff-two insertion theorem](cutoff-two-growth.md). This note gives a formula for the remaining neutral slope involving only cubics in the run lengths and radius.

## Neutral matrices and the marked factor

Take a circle with even run count $m$, marked run of bit 1 at index 0, and run lengths $L_0=1,L_1,\ldots,L_{m-1}\ge1$. Write $q$ for a Hamming mismatch and $t$ for a cyclic change. Let $X_b$ be the ordinary one-letter transfer matrix, with the previous candidate bit indexing its rows and the new candidate bit indexing its columns. A diagonal entry is 1 for a match and $q$ for a mismatch. An off-diagonal entry is $t$ times the match or mismatch weight of its column.

The neutral transfer at length $L$ is
$$
B_{b,L}=U_L(q)X_b-q(1-t^2)U_{L-1}(q)I,\qquad
U_L(q)=\frac{1-q^L}{1-q},
$$
with $U_0=0$. Cayley–Hamilton gives equality with $X_b^L$ at $L=1,2$, and the formula obeys the neutral recurrence independently in each length.

For $j>0$ temporarily take $x_j$ as an independent variable standing for $q^{L_j}$. The diagonal $t^0$ entries of $B_{b,L_j}$ are 1 and $x_j$, in the match and mismatch positions. Its off-diagonal coefficient at $t^1$ is $q^{\mathbf 1_{\text{column}\ne b}}(1-x_j)/(1-q)$. Both diagonal coefficients at $t^2$ are $(q-x_j)/(1-q)$. The marked factor in the difference between lengths two and one is
$$
B_{1,2}-B_{1,1}=q(X_1-I)+qt^2I.
$$
Its only $t^0$ contribution is the mismatching diagonal entry $q^2-q$. Its two off-diagonal $t^1$ coefficients are $q,q^2$, and its diagonal $t^2$ coefficients are $q$.

## A common denominator of degree four

Subtract the neutral trace of the factors in original order from their trace grouped by color, using the marked factor difference in both products. Extract degrees $0,2,4$ in $t$ and divide by $1-q$ for the cumulative Hamming count.

In a product term with marked degree zero, the marked factor supplies $q^2-q=-q(1-q)$, cancelling the cumulative denominator. At most four other factors have positive $t$ degree and each supplies at most one remaining denominator $1-q$. If the marked degree is one or two, at most three other factors have positive $t$ degree, leaving at most four denominator factors including the cumulative one.

Clear with $(1-q)^4$. A nonmarked numerator factor with positive $t$ degree has degree at most one in $q$ while holding $x_j$ independent. A nonmarked factor of degree zero in $t$ has degree zero in $q$ with that convention. With $p$ nonmarked positive-degree factors, a marked degree-zero term then has numerator $q$-degree at most $1+p+(4-p)=5$ after clearing. A marked positive-degree term has degree at most $2+p+(3-p)=5$. The numerator remains separately affine in the $x_j$, since each comes from its one run factor. It therefore has the form
$$
\sum_{S\subseteq\{1,\ldots,m-1\}}\ \sum_{j=0}^{5}
C_{S,j}\,q^j\prod_{\ell\in S}x_\ell ,
$$
with integer coefficients determined solely by the marked run count and the two product orders.

Substitute $x_\ell=q^{L_\ell}$ and extract $q^d$ using $(1-q)^{-4}=\sum_{v\ge0}\binom{v+3}{3}q^v$. This gives the exact neutral gap growth
$$
\sum_{S,j} C_{S,j}\,F\left(d-j-\sum_{\ell\in S}L_\ell\right),
\qquad
F(v)=
\begin{cases}\binom{v+3}{3}&v\ge0,\\0&v<0.\end{cases}
$$
For a fixed run count, split along the finitely many hyperplanes $d=j+\sum_{\ell\in S}L_\ell$. In each region the growth is a polynomial of total degree at most three in the lengths and radius. Proving all these cubics nonnegative at eligible integer points would settle the neutral inequality for that run count. The regions can be unbounded, and the formula alone does not prove their signs or provide a radius bound uniform in the run count.

## Exact replay

The [integer checker](check_neutral_cubics.py) constructs the numerator by exact matrix multiplication and checks its binomial coefficient formula against independently evaluated neutral transfers. For four, six, eight, ten and twelve runs it returns respectively 0, 124, 428, 1,080 and 2,383 nonzero terms. The formula agreed at all 2,425 checked radii, including radii on both sides of the midpoint.

The [separate restoration replay](check_neutral_growth.py) checked 5,973 proper radii at 843 marked profiles by generating candidates from their original linear change positions. At each radius it recovered the literal volume difference as neutral plus restoring terms and found both slopes nonnegative. These tests check the identity and give finite evidence for the sign. The general neutral sign remains open.
