# Two arbitrary cyclic intervals of marked edges

Use the parity convention, $M,U,F_m$ and the one-interval shrinking identity in the [single-interval audit](arc-audit.md). Put $T_j=t^{j-1}F_j(1/t,y)$ for $j\ge1$, $T_0=0$, $s=1+y$, and $\delta=y(1-t^2)$. For integers $c\ge h\ge 1$, take two cyclic marked intervals with lengths $c,h$ and separating unmarked gaps of lengths $a,b>0$. Let $A=a+b$ and $n=A+c+h$. Write $Z_{\rm split}$ for this configuration and $Z_j$ for a single interval of $j$ marks on the same cycle. Then
$$
Z_{c-h}-Z_{\rm split}=(1-y)^2(1-t^2)\left[
 F_{a+1}F_{b+1}T_c T_h
 +s\sum_{i=1}^{h-1} F_{A+2i} T_{c-i} T_{h-i}
\right].
$$
In particular at every cutoff having the prescribed parity, and through every admissible Hamming radius, the reference constant center dominates this center, for every length. The case $h=1$ recovers the requested singleton second arc; an arbitrary linear interval of changing edges produces one or two cyclic intervals after the seam correction. The all-length two-marked-interval result itself allows unrestricted positive lengths of both arcs.

To prove the identity, use the four-run trace difference with $M,U$ as letter matrices. Directly their commutator has vanishing diagonal, upper-right entry $y(1-y)(1-t^2)$ and lower-left entry $-(1-y)(1-t^2)$. Therefore
$$
Z_{c+h}-Z_{\rm split}=y(1-y)^2(1-t^2)^2 F_a F_b T_c T_h .
$$
This identity follows by commuting the two middle powers and applying their Cayley–Hamilton recurrences; the surviving scalar factor is $\operatorname{tr}(M[M,U]U)=\det[M,U]$.

Divide all further differences by $L=(1-y)^2(1-t^2)$. Add the one-block shrink from $c+h$ marks to $c+h-2$ marks. The new combined expression is
$$
\delta F_a F_b T_c T_h+F_{A+1} T_{c+h-1}
= F_{a+1}F_{b+1}T_c T_h+\delta F_{A+1} T_{c-1}T_{h-1}.
$$
Here $F_{a+b+1}=F_{a+1}F_{b+1}-\delta F_a F_b$, while the determinant for $U$ is $-\delta$, giving $T_{c+h-1}=T_cT_h+\delta T_{c-1}T_{h-1}$. Both identities follow from the two-term recurrences. At stage $i=1,\ldots,h-1$ the next single-interval shrink adds $F_{A+2i+1}T_{c+h-2i-1}$. The same addition formula for $T$ expands that into two terms. Combine its first term with the outstanding remainder using $F_{A+2i+1}+\delta F_{A+2i-1}=sF_{A+2i}$. This gives the summand at $i$ in the claim and leaves $\delta F_{A+2i+1}T_{c-i-1}T_{h-i-1}$. The last remainder vanishes since $T_0=0$. The final single interval contains $c-h$ marks, as required.

Each $t$ coefficient of each $F_j,T_j$ is symmetric unimodal in $y$ about $(j-1)/2$. Each product appearing in the bracket is therefore symmetric unimodal about the same point $(n-2)/2$ in every $t$ coefficient. Products preserve unimodality here because symmetric unimodal profiles decompose into nonnegative linear combinations of indicator functions of centered intervals. Summing through cutoff and radius cancels $1-t^2$ and one $1-y$; the remaining $1-y$ takes a first difference that is nonnegative for $d<n/2$. Apply the one-interval theorem from $c-h$ down to the reference of the same parity.

An independent direct enumeration checked all 19,530 cutoff-and-radius identities for every $a,b,c,h$ through $n=12$, including radii above the midpoint. [Verification](verify_two_arcs.py)
