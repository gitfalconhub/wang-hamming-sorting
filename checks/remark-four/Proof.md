# Grouping the ones of a binary word under a change cutoff

**Proof with Lean verification.** 13 December 2026, gitfalconhub research project. This proves [Hailin Wang’s Remark 4](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint). The even-cutoff argument is self-contained. The odd-cutoff argument uses [Kyle Marieb’s constant-center theorem](https://github.com/lefttosolve2/open-math-agents/pull/260296). The exact final result is [Wang.FixedWeight.remark_four](source/FullRemarkFour.lean). [An expanded statement](source/StatementAudit.lean) uses the two finite sets directly. No priority claim is made.

For a binary word $x$ of length $n$ put $J(x)=\#\{1\le i<n:x_i\ne x_{i+1}\}$. Write
$$
 V_k(y,h)=\#\{x\in\{0,1\}^n:J(x)\le k,\ d_H(x,y)\le h\}.
$$
Every position is labeled. Only the center's weight is held fixed. Given $y$ let $y_*$ consist of its ones followed by its zeros.

**Claim.** For all nonnegative integers $n,k,h$ with $0\le k\le n-1$ and $2h<n$,
$$ V_k(y,h)\le V_k(y_*,h). $$

The difficulty with a direct comparison by local sorting moves is that individual moves can decrease the count. The proof below changes variables so that the cumulative volume difference becomes a single first difference of a symmetric Laurent polynomial. We prove its sign by induction while retaining several auxiliary coefficients together. Keeping just the last coefficient would fail at cutoff ten.

## Part I. Positivity for cyclic products

## Positive Laurent polynomials

Write $[a]=1+z+\cdots+z^{a-1}$ for a positive integer $a$ and $[0]=0$.
For any integer $N$ let $\mathcal P_N$ consist of finite nonnegative
linear combinations of
$$
 z^j[a],\qquad j\in\mathbb Z,\quad a\ge1,\quad 2j+a-1=N.
$$
The zero polynomial belongs to every $\mathcal P_N$.
These are precisely the Laurent polynomials with nonnegative coefficients
symmetric about $N/2$ and weakly increasing up to that point. Indeed,
their coefficients in the displayed basis are successive differences on
the left half. The identity
$$
 [a][b]=\sum_{i=0}^{\min(a,b)-1}z^i[a+b-1-2i]
$$
implies $\mathcal P_M\mathcal P_N\subseteq\mathcal P_{M+N}$.

We use sequences $W=(W_0,W_1,\ldots)$ in $\mathcal P_0$.
Call the sequence increasing if $W_j-W_{j-1}\in\mathcal P_0$ for
$j\ge1$, and increasing at distance two if
$W_j-W_{j-2}\in\mathcal P_0$ for $j\ge2$. No comparison of values
at numerical $z$ is meant.

## Statement

Set $x_a=[a]$, $Y_a=z^a=1+(z-1)x_a$, $\tau=z-1$, and use
$$
 M_a=\begin{pmatrix}x_a&u\\Y_a&t x_a\end{pmatrix},\qquad
 K_a=(1+t)M_a-tx_a\,\mathrm{Id}
 =\begin{pmatrix}x_a&(1+t)u\\(1+t)Y_a&t^2x_a\end{pmatrix}.
$$
In particular $O=M_0=\left(\begin{smallmatrix}0&u\\1&0\end{smallmatrix}\right)$
and $K_0=(1+t)O$. The variable $t$ here is auxiliary.

Let $L$ be a cyclic list of $r$ nonnegative integer lengths, of total
$n$. The flag set $I$ consists of $c$ consecutive positions in the
cyclic order. It may be empty. Write $U$ for its complement. In the
trace use $T_i=K_{\ell_i}$ for $i\in I$ and $T_i=M_{\ell_i}$ elsewhere.
With $d\ge0$ even put
$$
 \mathcal F_{L,I,d}(t)=[u^{d/2}]
   \frac{\operatorname{tr}\prod_i T_i}{1-\tau^2u/(1-t)^2},
 \qquad m=r-d.
$$
All denominators below are units in the relevant formal series rings.
For a sequence $W$ and $e\ge0$ define
$$
 A_e(L,I,d;W)=[t^e]
    \left(\sum_{j\ge0}W_jt^j\right)\mathcal F_{L,I,d}(t).
$$

**Theorem.** Let $\delta\ge1$ be an integer and suppose
$$
 m=2e+\delta-c,\qquad 0\le c\le e+\lfloor\delta/2\rfloor .
 \tag{1}
$$
If $\delta$ is odd require that $W$ be increasing. If $\delta$ is even
it suffices for $W$ to be increasing at distance two. Then
$$
 A_e(L,I,d;W)\in\mathcal P_{n-m}.
 \tag{2}
$$
In particular $m\ge e+\lceil\delta/2\rceil\ge1$. The theorem includes
zero slots, with the status of each such slot specified by its flag.

## The base cases

First take $e=0$. Every flag disappears upon setting $t=0$, giving the
matrix $N_a=\left(\begin{smallmatrix}x_a&u\\Y_a&0\end{smallmatrix}\right)$.
We record the elementary proof that
$$
 H_d(L)=[u^{d/2}]\frac{\operatorname{tr}\prod_i N_{\ell_i}}{1-\tau^2u}
       \in\mathcal P_{n-m}\quad(m\ge1).
$$
For $d=0$ the value is $\prod_i x_{\ell_i}$. For $m=1$, $r$ is odd
and the value is $[n]$. To prove this, read the two states of the trace
as follows. A $0\to0$ step retains the slot, $0\to1$ omits it, and the
forced $1\to0$ has the two options $1$ (omit) and $\tau x_a$ (retain).
A nonempty retained set $S$ determines a unique expansion by pairing
every segment of omitted positions from its beginning. An odd leftover
is followed by a retained position with an extra $\tau$. The exponent
$\alpha$ of $u$ is the sum of $\lceil b/2\rceil$ over the omitted
segments of lengths $b$. We have
$2\alpha=r-|S|+\#\{\text{odd omitted segments}\}\le r$, as each odd segment
is followed by a distinct retained position. Hence $\alpha\le(r-1)/2$
for odd $r$. The entirely omitted cycle is impossible at odd $r$.
After extraction the sum is
$\sum_{\varnothing\ne S}\tau^{|S|-1}\prod_{i\in S}x_{\ell_i}=[n]$.

For $m\ge2$ and $d\ge2$ choose a shortest slot $b$, with neighbors
$a,k$. The matrix identity
$N_a(N_b-x_b\mathrm{Id})N_k=uY_bN_{a+k-b}$ gives
$$
 H_d(\ldots,a,b,k,\ldots)
 =[b]H_d(\ldots,a,k,\ldots)+z^bH_{d-2}(\ldots,a+k-b,\ldots).
$$
The new lengths are nonnegative. Both shorter lists have positive
rank and both terms have index $n-m$. This proves the constant claim
by induction on $r$. Multiplication by $W_0\in\mathcal P_0$ handles $e=0$.

If $d=0$ at any $e$, evaluate the lower triangular matrices at $u=0$.
The trace is $(1+t^{r+c})\prod_i x_{\ell_i}$. Here $r+c=2e+\delta>e$,
so $A_e=W_e\prod_i x_{\ell_i}$ has the desired index.

## Folding the terminal flags

For the remainder use induction on the lexicographically ordered pair
$(e,r)$, allowing $\delta,d,I,W$ to vary. Assume $e>0$ and $d\ge2$.
First suppose $c=e+\lfloor\delta/2\rfloor$, so that
$$
 m=e+\lceil\delta/2\rceil,\qquad c-m\in\{0,-1\}.
$$
At every unflagged slot substitute
$M_a=(K_a+t x_a\,\mathrm{Id})/(1+t)$.
Choosing scalar terms at positions $B\subseteq U$ leaves only $K$
matrices. With $u'=u(1+t)^2$, $K_a$ is conjugate to $M_a$ evaluated
at $(u',t^2)$ by the same diagonal matrix
$\mathrm{diag}(1/(1+t),1)$ for every slot. The denominator becomes
$1-\tau^2u'/(1-t^2)^2$. Extracting $u^{d/2}$ contributes $(1+t)^d$.
Since $|U|=r-c$, the net prefactor is $(1+t)^{c-m}$. Thus through
degree $e$ in $t$,
$$
 \mathcal F_{L,I,d}(t)\equiv
 (1+t)^{c-m}\sum_{\substack{B\subseteq U\\ |B|\le e}}
    t^{|B|}\left(\prod_{i\in B}x_{\ell_i}\right)
        \mathcal F_{L\setminus B,\varnothing,d}(t^2)
       \pmod {t^{e+1}}.
 \tag{3}
$$
The restriction $|B|\le e$ ensures $m-|B|\ge1$. The zero entries
among the lengths cause no division by a geometric sum.

Define $V$ by
$\sum_j V_jt^j=(1+t)^{c-m}\sum_j W_jt^j$.
For even $\delta$ this is just $V=W$. For odd $\delta$ it is
$$
 V_j=W_j-W_{j-1}+\cdots+(-1)^j W_0 .
$$
Grouping adjacent pairs from the left, with a possible last $W_0$,
proves $V_j\in\mathcal P_0$ since $W$ is increasing. Also
$V_j-V_{j-2}=W_j-W_{j-1}$ for $j\ge2$ in this odd case. Thus for
either parity both subsequences $V_{2i+\epsilon}$, $\epsilon=0,1$,
are increasing in $\mathcal P_0$.

For a summand of (3) put $b=|B|$, $e-b=2h+\epsilon$ with
$\epsilon\in\{0,1\}$, and $W'_i=V_{2i+\epsilon}$. Its contribution to
$A_e$ is exactly
$$
 \left(\prod_{i\in B}x_{\ell_i}\right)
 A_h(L\setminus B,\varnothing,d;W').
$$
The new rank is
$m-b=2h+\lceil\delta/2\rceil+\epsilon$. Thus (1) holds with order
$h<e$, no flags and $\delta'=\lceil\delta/2\rceil+\epsilon\ge1$.
The new weights satisfy either required monotonicity condition.
The induction gives index $n-\sum_{i\in B}\ell_i-(m-b)$ for the
smaller factor. The geometric sums contribute
$\sum_{i\in B}\ell_i-b$, giving $n-m$ as needed.

## Keeping the flags consecutive

Now assume $c<e+\lfloor\delta/2\rfloor$. Then
$$
 |U|=d+2e+\delta-2c\ge d+2\ge4.
$$
As $I$ is consecutive, so is $U$. Choose the first two slots of $U$
just after $I$ in cyclic order, with any starting point when $I$ is
empty. Write the two lengths as $a\ge b$ in either order. The identities
$$
 \begin{aligned}
 M_a M_b&=[b]K_a+z^b M_{a-b}O,\\
 M_b M_a&=[b]K_a+z^b O M_{a-b}
 \end{aligned}
 \tag{4}
$$
follow by multiplying and using $[a]=[b]+Y_b[a-b]$.
The first branch gives a new flag adjacent to the old flags, or the
first flag. The parameters become $r-1,c+1,n-b,m-1$ with $e,d,\delta$
unchanged. Condition (1) holds and induction applies at smaller $r$.
The factor $[b]$ gives the required total index, or zero for $b=0$.

In the second branch of (4), the total length so far is $n-2b$ and
$O$ has at least one unflagged neighbor. The exact products are
$$
 \begin{aligned}
 M_l O M_k&=uM_{l+k}+t[l][k]O,\\
 K_l O M_k&=uK_{l+k}+t[k]M_l O,\\
 M_l O K_k&=uK_{l+k}+t[l]O M_k .
 \end{aligned}
 \tag{5}
$$
These hold entrywise using $[l+k]=[l]+Y_l[k]=[k]+Y_k[l]$.
The third row covers the reversed orientation. A length-zero neighbor
enters (5) with its specified flag. In particular $K_0=(1+t)O$. In the
$t$ branch of the second row, $K_0$ becomes $M_0$ when $l=0$.

For every $u$ branch, $d$ and $r$ decrease by two while $m,c,e,\delta$
stay fixed. Any flag among the three slots is a boundary flag of
the cluster and is replaced by a flag at its boundary. Otherwise only
unflagged slots are replaced. The hypothesis on the flags therefore
persists. Induction on $r$ and the factor $z^b$ give index $n-m$.

For an explicit $t$ branch, the needed weighted coefficient is now
of order $e-1$ with the **same** weights $W$.

* In the first row of (5), $r$ and $m$ decrease by two, $c$ stays
  fixed, and the new list includes one unflagged $O$. The inequality
  $c\le e-1+\lfloor\delta/2\rfloor$ holds by nonterminality.
  The new total length is $n-2b-l-k$. The factors $z^b[l][k]$
  restore index $n-m$.
* In either flagged row, exactly one boundary flag becomes unflagged.
  Its slot survives alongside the unflagged $O$. The remaining flags
  are consecutive, possibly empty. Here $r,m,c$ each decrease by one,
  and the new rank is $2(e-1)+\delta-(c-1)$. Removing length $k$
  or $l$ from the intermediate total $n-2b$, with the respective
  factors $z^b[k]$ or $z^b[l]$, again gives the required index.

These branches use the induction hypothesis at smaller $e$. This proves
(2) in every case.

## The joint weights

The sequence required at the initial unflagged rank $m=2e+4$ is
$$
 W_j=z^{-(j+1)}[2\lfloor j/2\rfloor+2]\,[2\lceil j/2\rceil+2].
$$
Each term lies in $\mathcal P_0$. At distance two both geometric
lengths grow by two. For $j\ge2$ write $a,b$ for the two lengths in
$W_{j-2}$. The identity
$$
 [a+2][b+2]-z^2[a][b]=[2][a+b+2]
$$
shows $W_j-W_{j-2}\in\mathcal P_0$. The theorem needs only this
distance-two comparison at $\delta=4$. The generating function is
$$
 \sum_{j\ge0} W_j t^j
  =\frac{z^{-1}(1+z)^2}{(1-t^2)(1-zt)(1-t/z)} .
$$
Indeed, the coefficient of $t^j$ in the inverse denominator is
$\sum_{h=0}^{\lfloor j/2\rfloor}
 \sum_{i=0}^{j-2h} z^{2i-(j-2h)}$.
Grouping by the power of $z$ gives
$z^{-j}[\lfloor j/2\rfloor+1]_{z^2}[\lceil j/2\rceil+1]_{z^2}$,
which verifies the formula.

For $r=d+2e+4$ write $P_i=[t^i]\mathcal F_{L,\varnothing,d}$.
The resulting positive polynomial at index $n-2$ is
$$
 \boxed{\quad
 \sum_{i=0}^e z^i
   [2\lfloor(e-i)/2\rfloor+2]\,[2\lceil(e-i)/2\rceil+2]\ P_i
   = z^{e+1} A_e(L,\varnothing,d;W)\in\mathcal P_{n-2}.
 \quad}
$$
The index follows from $(n-m)+2(e+1)=n-2$. The argument uses no
positivity of the separate $P_i$ for $i>0$. For example at $e=4$,
$d=2$, and fourteen unit slots, $P_4=5+4z+5z^2$ decreases before the
midpoint. This example occurs for the actual center $y=(01)^7$ at
cutoff ten in the encoding below. The trace is
$\operatorname{tr}((M_1 O O M_1)^7)=u^7\operatorname{tr}(M_1^{14})$
since $O^2=u\,\mathrm{Id}$. Thus $[u^8]$ for the encoded word reduces
to $[u]$ on the fourteen unit slots. The joint inequality avoids that
obstruction.

## Part II. From the certificate to the original word counts

Take $k=2q$ with any integer $q\ge1$. If $n\le2q+1$ every candidate is admissible before imposing distance, so the two volumes agree. Otherwise encode each zero of $y$ by two ordinary lengths $(1,0)$ and each one by $(0,1)$. Take $r=2n$, $c=0$, $d=2n-2q-2$, so $m=2q+2$. Apply Part I with $e=q-1$, $\delta=4$ and the displayed joint weights. Write $P_j=[t^j]\mathcal F(t)$, without any separate sign assumption on these coefficients. We now extract the exact volume difference without any assumptions on the signs of individual changes of the center.

**Trace factorization.** For any two two-by-two matrices of common trace $R$ and determinant $p$, let $w$ denote the trace of their product. The trace of any word is a polynomial in $R,p,w$. Cyclically rotate and reduce equal neighbors by Cayley–Hamilton until only a constant, a single letter or a circularly alternating word remains. Powers of the product use trace $w$ and determinant $p^2$. For the grouped word, reducing each constant block separately gives degree at most one in $w$.

The grouped trace minus the original trace is
$$
 (w-2p)(R^2-2p-w) C(R,p,w).
$$
Work over $\mathbb Z[R,p]$ with $R,p$ independent. For the first root take
$$
 A_0=\begin{pmatrix}R&-p\\1&0\end{pmatrix},
 \qquad B_0=\begin{pmatrix}0&p\\-1&R\end{pmatrix}.
$$
Each has trace $R$ and determinant $p$. Their products in either order equal $p\,\mathrm{Id}$, so $w=2p$. For the other root take the pair $A_0,A_0$, giving $w=R^2-2p$. In both cases commutation makes the trace difference zero. Divide by the first monic factor and evaluate at the second root. The difference $R^2-4p$ is nonzero in the polynomial ring, proving both factors divide successively. This gives an integral quotient before specializing any variables, even when the specialized roots coincide.

**Bit transfer.** Set $v=u^{-1}$. Each encoded bit, after removing one scalar factor $u$, has matrix
$$
 A'=u^{-1}M_1O=\begin{pmatrix}1&1\\tv&z\end{pmatrix},\qquad
 B'=u^{-1}OM_1=\begin{pmatrix}z&t\\v&1\end{pmatrix}.
$$
If $T_y$ is the trace of this primed product then $R=1+z$, $p=z-tv$, $w=2p+v(1+t)^2$. Write $C'=C(R,p,w)$. The two exact identities are
$$
 T_{y_*}-T_y=v(1+t)^2\left(\tau^2-v(1-t)^2\right) C',\qquad
 \mathcal F(t)=[v^{q+1}]\frac{T_y}{1-\tau^2/(v(1-t)^2)} .
$$
Expand in $v^{-1}$ at infinity in the second identity. For $b\ge1$ the coefficient $[v^b]T_{y_*}$ is divisible by $t^{b-1}$ because the grouped polynomial is linear in $w$ and every $v$ from $p$ carries $t$. The denominator cannot lower the $t$ degree. The grouped term therefore contributes nothing through degree $q-1$. To see the sign explicitly, cancel the factor from the trace gap before extracting the coefficient,
$$
 \frac{T_y}{1-\tau^2/(v(1-t)^2)}
 =\frac{T_{y_*}}{1-\tau^2/(v(1-t)^2)}+v^2(1-t^2)^2C'.
$$
Consequently
$$
 \mathcal F(t)\equiv (1-t^2)^2 L(t)\pmod {t^q},\qquad L(t)=[v^{q-1}] C'.
$$
Here is the finite form used for verification. Put $b=q-1$ and
$\alpha_b=(z-1)^2(1+t+\cdots+t^b)^2$. For a polynomial $D=\sum D_i v^i$ define
$$
 {\cal T}_{k,a}(D)=\sum_{i\ge k}D_i\, a^{i-k}.
$$
The sum is finite and computes the coefficient at $v^k$ after multiplication by $1/(1-a/v)$ at infinity. Since $(1-t)^2\alpha_b\equiv(z-1)^2\bmod t^{b+1}$, one may take $P_j=[t^j]{\cal T}_{b+2,\alpha_b}(T_y)$ for $0\le j\le b$. This is the definition behind the [finite extraction](source/TraceRebuild.lean) in Lean.

The polynomial $L$ is reciprocal of formal degree $2b$, being a combination of $t^i(1+t)^{2(b-i)}$ for $0\le i\le b$. For each $j\le b$ let $a_j=1+\lfloor(b-j)/2\rfloor$, $b_j=1+\lceil(b-j)/2\rceil$. Then
$$
 L(t)=\sum_{j=0}^b P_j t^j (1+t^2+\cdots+t^{2(a_j-1)})(1+t^2+\cdots+t^{2(b_j-1)}).
$$
Each summand is reciprocal at the stated degree. Upon multiplication by $(1-t^2)^2$, its only contribution through degree $b$ is $P_j t^j$ since $j+2a_j>b$. This determines the first half and therefore the entire polynomial. Only this exact identity is subsequently specialized.

**Path interpretation.** Set $t=z$, $v=T^2$. With $D=\operatorname{diag}(T,1)$, the primed matrices are $D^{-1}A^\mathsf{T}D$ and $D^{-1}B^\mathsf{T}D$ for
$$
 A=\begin{pmatrix}1&Tz\\T&z\end{pmatrix},\qquad
 B=\begin{pmatrix}z&T\\Tz&1\end{pmatrix}.
$$
Use the fraction field for the conjugation. The transposed matrices charge the mismatch to the departing state. This gives the same trace as the arriving-state convention below, by cyclically shifting the candidate states. At center bit $c$, the entry from state $a$ to $b$ is $T^{\mathbf1_{a\ne b}}z^{\mathbf1_{b\ne c}}$. In the trace the starting state must equal the candidate’s final bit, so each labeled candidate is counted once. The circular change count is even and closing the path adds one exactly when the linear count is odd. Thus the circular cutoff $2q$ agrees with the linear one.

At this specialization the trace gap is $v(1+z)^2(1-z)^2(1-v)C'$. To take the cumulative counts divide by $(1-v)(1-z)$ and take $[v^qz^h]$, now expanding at zero. The exact advantage is therefore
$$
 [z^h](1-z)(1+z)^2 L(z)
  =[z^h](1-z)\sum_{j=0}^{q-1} z^j [2a_j][2b_j] P_j.
$$
The sum inside the first difference is exactly the boxed joint expression in Part I, and belongs to $\mathcal P_{n-2}$. Its first difference is nonnegative through $2h\le n-2$ and zero at $2h=n-1$ by symmetry. This proves the claim for all positive even cutoffs. At cutoff zero the two candidate words are constant, so the two centers give equal volumes.

## Part III. Odd cutoffs

The external input here is the constant-center inequality $V_k(y,h)\le V_k(\mathbf 1,h)$ from [Marieb’s solution to the original question](https://github.com/lefttosolve2/open-math-agents/pull/260296). It remains to check $V_k(\mathbf 1,h)=V_k(y_*,h)$ for odd $k$.

If the two blocks of $y_*$ are nonempty, cut every candidate at their common seam. Measure mismatch bits relative to the center. Their total weight is the Hamming distance. Let $J_0$ be the sum of the linear changes inside the two mismatch blocks, and let $\eta$ indicate that their two seam bits differ. The total candidate change counts for the constant and grouped centers are respectively $J_0+\eta$ and $J_0+1-\eta$. For $J_0<k$ both are admissible, and for $J_0>k$ neither is admissible. When $J_0=k$ is odd, precisely one block has odd internal change count and therefore has different first and last bits. Reverse that block. This is a weight-preserving involution which fixes $J_0$ and toggles $\eta$. Consequently the counts agree. For an empty block both centers are constant up to complementation and the result follows as well.

## Credits and verification status

The underlying problem is Hailin Wang's. The definitions agree with the [Left to Solve statement](https://lefttosolve.com/p/mo-491521) credited to @sarrazola, as recorded in [the project's adapter at the reviewed public revision](https://github.com/gitfalconhub/wang-hamming-sorting/blob/9231e7cf6d18290ed20f9b0e661ff262e2192b10/WangEight/Original.lean). Marieb's result is used only in Part III. The manuscript was developed with research assistance from OpenAI Codex, including independent agent calculations and internal reviews. The wider project also received earlier help from Gemini.

### Correspondence with the Lean proof

The implementation avoids negative powers of the change variable. With a new variable $s$, it uses
$$
 \widetilde M_a=\begin{pmatrix}s x_a&1\\Y_a&s t x_a\end{pmatrix},
 \qquad
 \widetilde K_a=\begin{pmatrix}s x_a&1+t\\(1+t)Y_a&s t^2 x_a\end{pmatrix}.
$$
These arise by setting $u=s^{-2}$, multiplying each matrix by $s$, and conjugating by $\operatorname{diag}(s,1)$. If the original product trace is $D(u)$, the new trace is $s^r D(s^{-2})$. No inverse is needed in the implementation. For $m=r-d$, $d$ even, the finite tail
$$
 {\cal T}_{m,\,(z-1)/(1-t)}\big(s^r D(s^{-2})\big)
$$
is the same extraction as in Part I. Indeed, a term with $u$ degree $j$ now has $s$ degree $r-2j$, and the ones retained in the tail contribute powers $d-2j$ of $(z-1)/(1-t)$.

The implementation uses a prefix of flagged slots and an ordinary suffix. The measure for recursion is three times the flag count plus twice the number of ordinary slots. Promoting an adjacent pair to a single flag reduces that measure by one. In the terminal fold, the recursion inside the sum proceeds through the ordinary suffix. After the fold all flags have been removed. This permits induction on one natural number while tracking the order separately.

* [RankOne](source/RankOne.lean) treats the odd cycle at rank one. At $s=z-1$ the two row sums of each matrix at $t=0$ are both $Y_a$. The second diagonal in this common triangular basis is $-1$. Thus the trace is $z^n-1$, and at $s=0$ the odd product has trace zero. This gives $[n]$ even when some slots have length zero.
* [Cyclic](source/Cyclic.lean) and [CyclicTerms](source/CyclicTerms.lean) prove both orientations of (4) and the first two rows of (5). Starting immediately after the flags makes those two rows sufficient. [TerminalFold](source/TerminalFold.lean) implements the terminal subset expansion recursively. [CyclicSign](source/CyclicSign.lean) proves weighted positivity for every valid pair of lists with no extra sign or combinatorial assumptions.
* [EncodedSeries](source/EncodedSeries.lean) identifies the series coefficients with the finite polynomial extraction. [OriginalCertificate](source/OriginalCertificate.lean) derives the exact signed difference of the original counts. [LaurentSign](source/LaurentSign.lean) gives the sign through the midpoint.
* [FullRemarkFour](source/FullRemarkFour.lean) proves the sign for encoded words and combines it with the separate treatment of cutoff zero and [OddRemarkFour](source/OddRemarkFour.lean).

See [the verification record](README.md) for source provenance, the axiom audit, and replay instructions.
