# Why four padding lengths suffice

[Theorem and case split](README.md) · [Counting formula](ledger.md)

Let $G_k(y,s)$ denote the grouping gap for a binary word $y$, change cutoff $k$ and radius $s$. At cutoff four and radius $d=p+E-1$ write

$$
A(m)=G_4(B'0^{E+m},d)-G_4(B0^{E+m},d).
$$

We show $A(m+1)-A(m)\ge0$ for every $m\ge3$. This extends any common lower bound at $0\le m\le3$ with $E+m\ge1$ to all proper positive paddings. The [Lean transfer](../../WangSorting/MarkedRuns.lean) requires the sign of the slope as a hypothesis. The proof below supplies it.

## Evaluating the slope at long padding

Put $M=E+m$ and $n=|B|+M=2d+1+m$. The [representative bounds](ledger.md) give old and new height bounds $H=d+3$ and $H'=d+4$. Here height means the largest score at rank at most four. At $m\ge3$ we have both $n>d+H$ and $n+1>d+H'$.

Apply the theorem `step_from_height` in [MarkedRuns](../../WangSorting/MarkedRuns.lean) to the two cores at the same padding $M$. Use the same arbitrarily large even padding $2P\ge\max(M,d+1)$ for the evaluation on the right, taking the theorem's parameters $b=M-1$ and $t=2P-M$. Subtracting the identities gives

$$
A(m+1)-A(m)=
\sum_{s=0}^{d-1}
\bigl(G_2(B'0^{2P},s)-G_2(B0^{2P},s)\bigr).
$$

This theorem uses the [long-run recurrence](../../WangSorting/LongRun.lean) and the vanishing second difference of the gap once the heights have stabilized. In particular the left side is the same for all $m\ge3$, since two choices of $m$ admit a common sufficiently large $P$.

## The cutoff-two difference

Fix $s<d$ and take $P>2d+2|B|+4$. Rotate the exterior zeros to put $P$ at each end of each core. Do the same for the grouped cores. This is legitimate because at an even cutoff the linear and circular tests are equivalent. Closing the circle adds one change exactly when the linear count is odd, and rotating preserves the circular test and the distance.

At cutoff two a candidate is empty, full or a circular interval of ones, identifying a word with its set of one-sites. The full word is outside the ball. A wrapping interval meeting the core would include an entire pad and is also outside. The wrapping intervals confined to the pads contribute equally to the actual and grouped balls of each length, since their distance depends only on their size and the weight. Thus we need only the empty word and ordinary nonempty intervals.

Write $w$ for the old core weight. Let $x$ record mismatches, so the coefficient of $x^s$ after division by $1-x$ counts words in the ball. We compute the old ball minus the new ball for the actual center, then subtract the same difference for the grouped center. The result is the desired increase in the grouping gap.

For either center read the two arms $L,R$ outward from the old mark, excluding the mark and including the pads. The grouped mark is taken to be an outer one when the original mark is one, or the zero immediately following the ones when it is zero. Duplicating this grouped mark gives precisely the new grouped center, with the same outer pads.

For an arm $C$ use steps $+1$ for zero and $-1$ for one, and prefix sums $u_0=0,\ldots,u_t$. Write

$$
\Phi(C)=\sum_{j=0}^t x^{u_j},\quad
I(C)=\sum_{0\le i<j\le t}x^{u_j-u_i},\quad
D(C)=(1+x)\sum_{u_{i+1}=u_i-1}x^{u_i-1}.
$$

The first two sums enumerate prefixes including the empty one, and nonempty intervals, by zeros minus ones. Telescoping the differences $x^{u_i}-x^{u_{i+1}}$ gives

$$
\Phi(C)=\frac{1-x^{u_t+1}}{1-x}+D(C).
$$

We use $\Phi(C)=1/(1-x)+D(C)$ through the degrees needed below. Indeed each arm under consideration ends with $P$ zeros and has at most $|B|$ other sites. The omitted term starts in degree at least $P-|B|+1$. Every factor it can multiply has lowest degree at least $-|B|$, so it cannot affect degree $s$.

### A zero mark

An interval crossing the mark gains one mismatch. Each new interval covering just one copy is specified by a prefix of the corresponding arm, possibly empty. Intervals avoiding the mark and the empty word keep their distances. The actual old-minus-new ball series is therefore

$$
x^{w+1}\left(\Phi(L)\Phi(R)-\frac{\Phi(L)+\Phi(R)}{1-x}\right)
=x^{w+1}\left(D(L)D(R)-\frac1{(1-x)^2}\right)
$$

through the required degrees. On the grouped side one arm contains only zeros. Its down-step sum vanishes. Subtracting leaves $x^{w+1}D(L)D(R)$, with nonnegative coefficients.

### A one mark

Intervals avoiding the mark gain a mismatch, as does the empty word. Intervals covering the mark preserve their distance upon covering both copies. Split intervals again correspond to two arm prefixes. Thus the actual old-minus-new series is

$$
x^w\bigl(1+F(L)+F(R)\bigr),\qquad F(C)=I(C)-\Phi(C)/(1-x).
$$

Prepend a bit $c$ with step $r$ to $C$. Then $I(cC)=I(C)+x^r\Phi(C)$ and $\Phi(cC)=1+x^r\Phi(C)$. Hence in the required degrees

$$
F(cC)-F(C)=\frac{(1-x^{r+1})\Phi(C)-1}{1-x}
=\begin{cases}
-1/(1-x)&c=1,\\
x/(1-x)+(1+x)D(C)&c=0.
\end{cases}
$$

Build both arms by prepending the core bits to the common pads $0^P$. The two starting terms and all increments depending only on the number of zeros and ones cancel upon subtraction of the grouped expression. In the grouped arms no outward zero precedes a one, so every $D(C)$ arising when a zero is prepended vanishes there. The remaining terms on the actual side are nonnegative.

Thus each summand in the slope formula is nonnegative for either mark. This proves the padding claim.
