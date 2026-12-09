# Six circular runs with comparable lengths at cutoff four

The current Lean theorem covers arbitrary positive lengths at all even cutoffs. The written argument below establishes earlier sufficient conditions and records related formulas. [Six-run theorem](../WangSorting/SixRunFormalTheorem.lean)

**Theorem.** Let a binary center have six nonempty circular runs. If the longest run has at most twice the length of the shortest, sorting the center weakly increases the number of words with at most four linear bit changes within every integer radius $0\le d<n/2$. All six lengths may grow independently in this range.

A more general sufficient condition is the following. For each cyclic ordering of the six lengths starting at a run of length $a\ge3$, write the lengths as $(a,v,p,q,r,w)$. Require
$$
q\le\max(p+r,v,w),\qquad |p-v|\le\max(q,r,w),\qquad |r-w|\le\max(q,p,v).
$$
No inequalities are required for runs of length one or two.

## Trace and coefficients

Use the transfer matrices $M,N$, determinant factor $D=t^2(1-t^2)(1-y)^2(1+y)^2$, run polynomials $F_j,T_j$, intervals $U_j$ and quadratics $E_j$ of the [three-minority-bit proof](four-singletons.md). Set $s=1+y$. Write $DH$ for the sorted trace minus the six-run trace. The expansion with traceless matrices $2M-sI$ and $2N-sI$ in that proof applies to arbitrary lengths and gives
$$
4H=\sum_{\{u,v\}}T_uT_v\prod_{i\notin\{u,v\}}F_i+
   [4t^2(1+y^2)-2(1-y)^2]\prod_i F_i.
$$
The sum has one term for each of the six adjacent pairs of run positions. Subscripts here indicate the length of the indexed run. The ball-volume gain at radius $d$ equals $[y^d](1-y)s^2[t^2]H$. Thus it suffices to prove that $s^2[t^2]H$ has symmetric unimodal coefficients with center $(n-2)/2$.

Write $L_j=1+y^j$. The coefficients of $t^0,t^2$ in $F_j$ are $U_j,E_j$, and those of $T_j$ are $L_j,jyU_{j-1}$. Consequently $4[t^2]H$ contains the central term $4(1+y^2)\prod_iU_i$. The contribution of each cyclic ordering $(a,v,p,q,r,w)$ to the remaining terms is
$$
2ay\,U_{a-1}U_{v+w}U_pU_qU_r+2E_a C,
$$
where
$$
\begin{aligned}
C={}&(1+y^q)U_{p+r}U_vU_w\\
 &+(y^p+y^v)U_qU_rU_w\\
 &+(y^r+y^w)U_qU_pU_v.
\end{aligned}
$$

To derive this positive expression, pair the two terms in $[t^2]T_a$ using $L_vU_w+L_wU_v=2U_{v+w}$. For the $E_a$ coefficient the four surviving adjacent pairs are consecutive pairs of the chain $(v,p,q,r,w)$. Group its first two and its last two using the same interval identity. After dividing by two the result is
$$
C=L_p U_{v+q}U_rU_w+L_r U_{q+w}U_vU_p
    -(1-y)^2U_vU_pU_qU_rU_w.
$$
Substitute $U_{v+q}=U_q+y^qU_v$ and $U_{q+w}=U_q+y^qU_w$, then use $L_p U_r+L_r U_p=2U_{p+r}$. The displayed positive expression results from
$$
L_pU_rU_w+L_rU_vU_p-(1-y)^2U_vU_pU_rU_w
 -(1-y)U_{p+r}U_vU_w=(y^p+y^v)U_rU_w+(y^r+y^w)U_pU_v.
$$
This last identity follows by multiplying through by $(1-y)^2$ and replacing $(1-y)U_j$ by $1-y^j$. The resulting decomposition of $C$ is [verified in Lean over any commutative ring](../WangSorting/SixRunAlgebra.lean). The trace and unimodality arguments here are paper proofs.

## Unimodality

For integers $b,c\ge0$, the product $(y^b+y^c)U_j$ is symmetric unimodal whenever $|b-c|\le j$. Indeed its two equal uniform intervals overlap or are adjacent. Each of the three conditions ensures that the matching pair of shifts in $C$ has an interval factor at least as long as its separation. Every other interval factor and $E_a$ is symmetric unimodal with nonnegative coefficients. Such products remain symmetric unimodal, as follows by decomposing each factor into a nonnegative sum of centered intervals and convolving. If $a\le2$, then $E_a=0$ and this check is unnecessary.

The term in $ay$ also has this property, allowing zero exterior coefficients, as does the central term after multiplication by $s^2$, since $s^2(1+y^2)$ has coefficients $1,2,2,2,1$. Every summand of $4s^2[t^2]H$ has the same symmetry center $(n-2)/2$, as can also be checked by adding the centers of the displayed factors. Its first difference at $d<n/2$ is therefore nonnegative, with an upper central tie possible at odd $n$.

If the minimum run length is $m$ and every run has length at most $2m$, then $p+r\ge2m\ge q$, and both absolute differences are at most $m\le q$. This gives the stated family.

## Consequences for six arbitrary run lengths

Write $G(d)$ for the sorted ball volume minus the original ball volume at radius $d$ and $L$ for the longest run. The positive expression also gives two statements with **no restrictions on the run lengths**.

* For every $d\ge0$, the sum $\sum_{j=0}^d G(j)$ is nonnegative. This sum is the coefficient of $y^d$ in $s^2[t^2]H$, and every displayed factor has nonnegative coefficients.
* For every integer radius with $2d+L<n$, already $G(d)\ge0$. To see this, each potentially separated pair is of the form $(y^u+y^v)P$ with symmetric unimodal $P$ and overall center $(n-2)/2$. Take $u\le v$. The earlier translate is centered at $(n-2-v+u)/2$, the later one at $(n-2+v-u)/2$. Both have nonnegative first difference at any integer $d$ satisfying $2d\le n-1-(v-u)$, including a central tie for an odd formal degree. The three separations in any term are $q$, $|p-v|$ and $|r-w|$, each at most $L$. Every remaining term has nonnegative first difference throughout the proper range.

## From sorted centers to Wang’s constant center

For sorted runs of lengths $A,B$, Cayley–Hamilton and $\operatorname{tr}(M)=\operatorname{tr}(N)$ give
$$\operatorname{tr}(M^{A+B}-M^AN^B)=F_AF_B\operatorname{tr}(M^2-MN)
=(1-t^2)(1-y)^2F_AF_B.$$
The first equality follows upon expanding $M^A$ and $M^B-N^B=F_B(M-N)$; any scalar part of $M^A$ contributes zero trace. Hence the constant-minus-sorted ball gain at cutoff four is $[y^d](1-y)[t^4](F_AF_B)$. For $j\ge1$ and $h\ge0$, the coefficient of $y^u$ in $[t^{2h}]F_j$ is
$$\binom{u}{h}\binom{j-1-u}{h}\qquad(0\le u<j).$$
This follows by taking the coefficient of $t^{2h}$ in the generating function for $F_j$ given in the [three-minority-bit proof](four-singletons.md). The sequence is symmetric and nondecreasing to its midpoint: for consecutive nonzero terms the ratio at $u+1$ to the term at $u$ is $(u+1)(j-1-u-h)/((u+1-h)(j-1-u))$, which is at least one for $2u\le j-2$. The products contributing to $[t^4](F_AF_B)$ are therefore symmetric unimodal about $(n-2)/2$. This proves constant-center dominance over the sorted center; the case of a zero run length is equality. In particular every sorting case proved above also gives Wang’s original constant-center comparison.

[Direct word-count verification](../checks/four_six_runs.py)
