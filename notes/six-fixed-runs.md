# Sorting six cyclic runs at every even cutoff

Let a cyclically indexed binary center have six successive runs of lengths $p_1,1+a,p_2,1+b,p_3,1+c$, alternating between ones and zeros. Suppose $1\le p_i\le4$. For every choice of nonnegative integers $a,b,c$, every even change cutoff $k$, and every proper radius $2d<n$, the center $1^{p_1+p_2+p_3}0^{3+a+b+c}$ has at least as many admissible neighbors. The lengths of the three zero runs vary independently without an upper bound. Complementation gives the same theorem when the three bounded runs consist of zeros. The certificate below uses exact integer arithmetic.

In particular this gives a same-weight sorting theorem for every center with three isolated ones at **every even cutoff**. Combined with the four-run trace formula, it covers all centers in which one digit occurs at most three times. The separate cutoff-four proof gives an elementary argument for that special case. [Four-run formula and elementary cutoff-four proof](four-singletons.md)

## From the original volume to three recurrences

Use $t$ to count changes and $z$ to count Hamming mismatches. The matrices associated with a zero or a one of the center are

$$M=\begin{pmatrix}1&tz\\t&z\end{pmatrix},\qquad N=\begin{pmatrix}z&t\\tz&1\end{pmatrix}.$$

Each matrix entry, indexed by the previous and current candidate bits, contributes one factor $t$ for changing the bit and one factor $z$ for a mismatch with the current center bit. The trace of the product counts all indexed words by their circular change count and Hamming distance from the center. Closing a binary word adds one change exactly when its linear change count is odd. Thus summing the trace through an even cutoff gives precisely Wang’s original linear test.

Write $P=p_1+p_2+p_3$, $n_0=P+3$ and $n=n_0+a+b+c$. Set

$$D(a,b,c)=\frac{\operatorname{tr}(N^{P}M^{3+a+b+c})-\operatorname{tr}(N^{p_1}M^{1+a}N^{p_2}M^{1+b}N^{p_3}M^{1+c})}{(1-t^2)(1-z)^2}.$$

The numerator vanishes at $t=1,-1$ because every candidate has an even number of circular changes and the unrestricted distance enumerator is $(1+z)^n$. It vanishes at $z=1$ because distance is then ignored. Coefficients at each change degree are symmetric about $n/2$ by complementing the candidate, so the derivative at $z=1$ vanishes as well. Therefore $D$ is a polynomial with integral coefficients. Its coefficient at each $t$-degree is symmetric in $z$ about $(n-2)/2$. The desired volume gain equals $[t^kz^d](1-z)D$.

The characteristic polynomial of $M$ gives separately in each gap variable the same recurrence

$$D_{j+2}=(1+z)D_{j+1}-z(1-t^2)D_j.$$

Define $E(a,b,c)$ from the identical eight corner polynomials $D(a,b,c)$, $a,b,c\in\{0,1\}$, using the neutral recurrence $E_{j+2}=(1+z)E_{j+1}-zE_j$ in each variable. For the multivariate generating functions of $D$ and $E$, the quotient is the product, over the three gap variables $x$, of

$$\sum_{r\ge0}\left(\frac{t^2zx^2}{(1-x)(1-zx)}\right)^r.$$

This follows from the ordinary denominator $1-(1+z)x+z(1-t^2)x^2$ and the neutral denominator $(1-x)(1-zx)$. They give the same numerator operator $D_0+x(D_1-(1+z)D_0)$ in each coordinate. These operators commute across the three coordinates.

The coefficient of $x^j$ in each correction factor, at each degree in $t$, is nonnegative, symmetric and unimodal in $z$ about $j/2$. To see this, expand $((1-x)(1-zx))^{-1}=\sum_{l\ge0}(1+\cdots+z^l)x^l$. Products of uniform intervals are symmetric unimodal, as are products of nonnegative symmetric unimodal polynomials with specified centers. Indeed each such polynomial decomposes into a nonnegative sum of centered uniform intervals. The factor $z^r$ accounts for the $2r$ units of $x$-degree. Consequently it suffices to establish these properties for each coefficient of $E$ about $(n-2)/2$. Symmetry holds at the corners and is preserved by the recurrence. The remaining requirement is nonnegativity of $[t^kz^d](1-z)E$ for $0\le 2d\le n-2$, including the constant coefficient. For odd $n$ the next radius $(n-1)/2$ ties by the symmetry of $D$.

## The exact finite certificate for unbounded gaps

Solving the neutral recurrence in one coordinate gives

$$(1-z)E_j=(D_1-zD_0)-z^j(D_1-D_0).$$

Apply this successively in the three coordinates. For each subset $S\subseteq\{1,2,3\}$ let $R_S(t,z)$ be the result on the eight corner array of applying $D_1-zD_0$ in every coordinate outside $S$ and $D_0-D_1$ in each coordinate in $S$. Put $g=(a,b,c)$ and $g(S)=\sum_{i\in S}g_i$. The desired first difference in $E$ is exactly the integer-valued function

$$H_k(g,d)=\sum_{S,h}[t^kz^h]R_S\ \max\{0,d-g(S)-h+1\}.$$

The denominator left after taking one $1-z$ difference is $(1-z)^2$, whose coefficient at nonnegative index $l$ is $l+1$. This gives the formula including its behavior at negative indices. Degrees not occurring in any $R_S$ have zero first difference.

For a fixed triple and change degree, $H_k$ is affine on each closed cell cut out by the planes $d-g(S)=h-1$ in the four variables $(a,b,c,d)$. Intersect the nonnegative orthant with $2d\le n_0-2+a+b+c$. If all three bounded runs are equal, rotation and reflection permit $a\le b\le c$, since the dihedral group on three positions realizes every permutation. For all other triples the three gaps are unordered. For every coordinate separately, retain the union of the face where it vanishes and the half-space where it is at least one. This retains every integer point. Cut also at the coordinate planes of height one.

Each retained closed cell is pointed because it is contained in the nonnegative orthant. Its vertices occur at intersections of four linearly independent planes from this list, including the domain boundaries. Each extreme recession ray annihilates at least three linearly independent boundary or subdivision normals. This applies to lower-dimensional cells using their enclosing equalities. One can see the criterion by intersecting the cell’s closed homogenized cone with $a+b+c+d+u=1$, where $u$ is the homogenizing coordinate. Positive-$u$ extreme points normalize to vertices and zero-$u$ points give recession directions. The checker uses integer determinants to enumerate all these candidate intersections and directions and evaluates each hinge homogeneously. It also tests extra feasible intersections, which only strengthens the check.

At every retained finite candidate the check establishes $H_k>-1$. On every recession direction it establishes nonnegative slope. Convex combinations and nonnegative recession multiples therefore keep $H_k>-1$ on every retained cell. Since $H_k$ is integer-valued on the integer lattice, it is nonnegative at every required parameter tuple. The triples have 20 unordered length profiles because cyclic rotation and reflection act on the three one-runs as the full symmetric group and the three zero gaps range independently. The check inspects each nonzero seed degree separately, so positive-kernel restoration proves the result at every even $k$, including cutoffs beyond those present in the seeds.

Run `python3.11 -B checks/fixed_six_runs.py` from the repository root to reproduce the exact certificate using the standard library. Adding `--smt` invokes an independent QF_LIA nonnegativity check using `z3-solver`, with no symmetry or cell partition. [Checker](../checks/fixed_six_runs.py)

Across all 20 profiles, the standard-library checker verified 82,482 per-profile rational vertices and 192 per-profile recession directions across 86 nonzero profile/degree pairs. Z3 independently returned UNSAT for each of the 86 unrestricted integer counterexample queries. A second program uses the original linear definition and a last-bit recurrence to count words, then compares those counts with the predicted volume differences after restoring the positive kernels. It matched all 17,320 coefficients tested, including upper-half radii. The shared neutral-gap recurrence appeared earlier in our work on the constant-center comparison. Here both terms of the trace difference vary with the three gaps, and the reference preserves the number of ones. [Direct original-word check](../checks/check_fixed_six_words.py) · [Earlier public gap-lifting note](https://lefttosolve.com/api/desk/board?problem=mo-491521&since=955708)

## Why this covers all placements of three minority bits

For positive run lengths $A,B,C,L$, the four-run trace factorization gives the full sorted-minus-original trace as

$$t^2(1-t^2)(1-z)^2(1+z)^2 F_A F_B F_C F_L,\qquad F_0=0,\quad F_1=1,\quad F_{j+2}=(1+z)F_{j+1}-z(1-t^2)F_j.$$

This is an identity in both variables. Its commutator proof is given in the separate four-run derivation. Each $t$-coefficient of $F_j$ is nonnegative symmetric unimodal about $(j-1)/2$. Indeed $\sum_{j\ge1}F_j x^{j-1}=((1-x)(1-zx)-zt^2x^2)^{-1}$. Expanding in $zt^2x^2$ gives constant multiples of products of centered uniform intervals by exactly the argument for the correction kernels above, with the shift $z^r$ matching $x^{2r}$. Thus the $t^k$-coefficient of $t^2(1+z)^2F_AF_BF_CF_L$ is nonnegative symmetric unimodal about $(n-2)/2$. Its first difference in $z$ gives the desired volume comparison at every proper radius and every even cutoff, including $k=0$. Zero-run and two-run centers already equal a rotation of their sorted word. A three-minority-bit center can have at most six runs. When it has six, the three minority runs are singletons, exactly profile $(1,1,1)$ above. This proves the stated corollary. [Four-run trace factorization](four-singletons.md#centers-with-fewer-runs)
