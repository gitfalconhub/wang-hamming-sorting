# The cutoff-three endpoint comparison for rotations of the sorted center

For a nonempty length-$n$ center $y$, let $G_k(y,d)$ count the neighbors of $y00$ at distance at most $d+1$ with at most $k$ ordinary linear changes and with their last two bits equal. Write $y^*=1^w0^{n-w}$, where $w$ is the number of ones of $y$. Suppose that $y$ is any cyclic rotation of $y^*$. Then

$$G_k(y,d)\le G_k(y^*,d)\quad\text{and}\quad V_k(y,d)\le V_k(y^*,d)$$

for every odd $k$ and every integer $0\le2d<n$. This handles the two inequalities in the cutoff-four insertion reduction for every such rooted prefix, including one whose ones straddle the seam. The result is a weighted endpoint comparison and also explains why controlling the two possible equal endings independently fails. [Two-coordinate reduction](two-bit-recurrence.md)

## Exact generating polynomials

Let $q$ mark mismatches and $t$ mark ordinary linear changes. Put

$$P=\begin{pmatrix}1&t\\t&1\end{pmatrix},\quad M=P\operatorname{diag}(1,q),\quad N=P\operatorname{diag}(q,1),\quad F_0=0,\ F_1=1,\quad F_{r+2}=(1+q)F_{r+1}-q(1-t^2)F_r.$$

Set $H_r=(1+q)F_{r+1}-qF_r$. For every rotation the sorted-minus-rotated endpoint gap is given by

| Rooted prefix $y$ | $G_k(y^*,d)-G_k(y,d)$ |
| --- | --- |
| $0^a1^w0^b$ | $[t^{k-1}q^{d+1}](1-q^2)F_aF_wH_b$ |
| $1^a0^z1^b$ | $[t^{k-1}q^{d+1}](1-q^2)F_bF_zH_a$ |

In either case the corresponding unrestricted $V_k$ gap is $[t^{k-1}q^d](1-q^2)F_aF_bF_c$, with $c$ the middle-run length ($w$ or $z$). Zero-length outer runs are allowed. A constant word already equals its sorted center.

To derive the formulas, let $A_y$ be the ordered matrix product with $M$ for zero and $N$ for one. Write $u=(1,1)^{\mathsf T}$, $v=(1,q^2)^{\mathsf T}$. The polynomial that counts all words with equal last two bits by distance from $y00$ and linear changes is $u^{\mathsf T}A_yPv/(1+t)$. Left multiplication by $u^{\mathsf T}/(1+t)$ cancels the spurious first transition. The final factor $Pv$ adds the transition into the common last bit and its zero or two mismatches. For ordinary unrestricted words the corresponding polynomial is $u^{\mathsf T}A_yu/(1+t)$. Summing to a given radius and change cutoff divides the polynomial by $(1-q)(1-t)$ before extracting the coefficient.

Put $J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$. Direct multiplication gives $[N,M]=t(1-q^2)PJ$ and $PJP=(1-t^2)J$. Cayley–Hamilton gives $[N^w,M^a]=F_wF_a[N,M]$, including exponent zero. For $y=0^a1^w0^b$, the sorted minus original product is $[N^w,M^a]M^b$. After removing the common factor $t(1-q^2)F_wF_a$ from the endpoint trace difference, the remaining factor is $(1,-1)M^bPv$, since $u^{\mathsf T}P=(1+t)u^{\mathsf T}$. It equals

$$(1-t)(1-q)(H_b-tqF_b).$$

For $b=0,1$ this follows by direct multiplication. Both sides then obey the same characteristic recurrence in $b$. After division by $(1-q)(1-t)$ the term containing $tqF_b$ has even total $t$-degree, so it contributes zero at odd $k$. For the unrestricted count the remaining factor is $(1,-1)M^bu=(1-t)(1-q)F_b$, by the same two initial values and recurrence.

For $y=1^a0^z1^b$, the sorted minus original product is $N^a[N^b,M^z]$. Using $PJP=(1-t^2)J$ reduces the endpoint trace difference to $t(1-q^2)(1-t)F_bF_z\,u^{\mathsf T}N^aJv$. The last factor equals

$$(1-q)\bigl(H_a+t(1+q+q^2)F_a\bigr).$$

Check $a=0,1$ and apply the same recurrence. Once again the displayed term with the extra $t$ vanishes at odd cutoff. For the unrestricted $V_k$ comparison, complement and reverse both the center and the candidate to return to the first placement; the sorted reference remains sorted with the complemented weight. This proves each coefficient identity.

## Sign of the coefficients

At every $t$-degree, $F_j$ is symmetric unimodal and nonnegative in $q$ about $(j-1)/2$ for $j\ge1$. At every $t$-degree, $H_j$ has these same properties about $(j+1)/2$ for $j\ge0$. Indeed the generating functions satisfy

$$\sum_{j\ge0}F_{j+1}x^j=\frac1{(1-x)(1-qx)-qt^2x^2},\quad
\sum_{j\ge0}H_jx^j=\frac{(1+q)-qx}{(1-x)(1-qx)-qt^2x^2}.$$

At $t=0$ the coefficients are respectively $1+\cdots+q^j$ and $1+\cdots+q^{j+1}$. In each case the full series equals this neutral series times $\sum_{r\ge0}(qt^2x^2/((1-x)(1-qx)))^r$. Each coefficient of the latter at degree $(t^{2r},x^h)$ is a nonnegative sum of products of centered interval polynomials, shifted by $q^r$, with center $h/2$. Products of symmetric unimodal polynomials with nonnegative coefficients remain symmetric unimodal about the sum of the centers, by decomposition into nested centered uniform intervals.

In the endpoint formula, each $t$-coefficient of the product after $1-q^2$ therefore has center $(n-1)/2$. Its coefficient at $d+1$ is at least its coefficient at $d-1$ because $2d\le n-1$. In the unrestricted formula the center is $(n-3)/2$, and the coefficient at $d$ is at least the coefficient at $d-2$ because $2d-2\le n-3$. Interpret coefficients outside the support as zero. A zero factor $F_0$ gives equality immediately. This finishes both inequalities.

## The two equal endings cannot be separated

Take $n\ge5$, $d=2$, $k=3$, $y=0^{n-2}11$, and $y^*=110^{n-2}$. Restrict $G_3$ to the ending $11$. Both suffix bits mismatch $00$, leaving at most one mismatch on the prefix. Appending one to $y$ gives a single linear change. Changing any single prefix bit increases the change count by at most two. Hence all $n+1$ prefixes qualify. Appending one to $y^*$ gives two changes. Exactly the $n-4$ single flips strictly inside its zero run create two further changes and fail. The sorted reference has precisely five qualifying prefixes. Thus the isolated $11$ comparison goes in the opposite direction by $n-4$, even though the combined $00/11$ comparison holds for this entire family.

Even the combined $G_3$ can decrease during an adjacent swap which moves a one left. At $n=4,d=1$, the centers $0010,0100,1000$ have respective $(00,11)$ ending counts $(11,1),(10,1),(11,1)$. The first swap decreases the total from 12 to 11; moving the one to the fully sorted placement restores 12. The endpoint theorem compares the final sorted word directly.

The anchored statement at the head of lee-young-jik’s PR also includes the later cutoff-three bound. For length $N\ge2r+4$ it bounds $V_2(z,r)$ above by $(r+1)^2$ plus the number of **exactly three-change** words at **distance exactly $r+1$** whose first bit has the chosen value. This compares two counts at one center. It supplies neither ordering between two same-weight centers nor a separate upper bound on the $11$ contribution above. [Anchored cutoff-three update](https://github.com/lefttosolve2/open-math-agents/commit/d760627) · [Direct coefficient checks](../checks/odd_endpoints.py)
