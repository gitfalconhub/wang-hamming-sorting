# The completely alternating center at cutoff four

Let a binary word have length $2h$ and alternate at each step. Sorting its $h$ ones and $h$ zeros into two blocks increases or preserves the cutoff-four Hamming-ball count at every proper radius $d<h$.

Write $A$ and $B$ for the one-bit transfer matrices, with $t$ marking changes and $q$ marking mismatches. Set $C=AB$. The desired difference in the two cyclic trace polynomials is
$$D_h=\operatorname{tr}(A^h B^h)-\operatorname{tr}(C^h).$$
Summing its coefficients through $t^4q^d$ gives the original linear-jump volume difference at even cutoff four. [Trace-to-word bridge](../WangSorting/TraceBridge.lean)

Put $u=2q+t^2(1+q^2)$ and $v=q^2(1-t^2)^2$. These are the trace and determinant of $C$. The Cayley–Hamilton identity and cyclic invariance of the trace give
$$D_{s+2}=uD_{s+1}-vD_s+G_s,$$
where $G_s$ is the difference between the sorted trace and the trace on the four-run word $1^{s+1}0^{s+1}10$. Indeed, $B(uI-C)A=vI$. Since $D_0=D_1=0$, the solution is a sum of terms $K_lG_s$ with $l+s=h-2$, where $K_0=1$, $K_1=u$ and $K_{l+2}=uK_{l+1}-vK_l$. [Exact recurrence](../WangSorting/AlternatingAlgebra.lean)

The four-run trace identity factors $G_s=(1+q)^2 P_s$. The polynomial $P_s$ is the product of $(1-t^2)t^2(1-q)^2$ and two copies of the one-letter fundamental polynomial $F_{s+1}$. Its cumulative radius sequence has the signed reflection property at width $2s+2$. Centered interval convolution, centered powers of $q$, nonnegative integer multiples, and even powers of $t$ preserve that property with the corresponding width adjustments. [Four-run trace factorization](../WangSorting/SixRunFormalFour.lean) · [Interval convolution](../WangSorting/SixRunFormalBox.lean)

Only change degrees zero and two of $K_l$ can contribute, since $P_s$ contains $t^2$. For $l=j+1$ the kernel recurrence gives
$$K_{j+1}=(j+2)q^{j+1}+t^2q^j\left[\binom{j+3}{3}(1+q^2)+2\binom{j+2}{3}q\right] \pmod{t^4}.$$
Multiplying this expression by $(1+q)^2$ yields three nonnegative centered interval convolutions. The only nonconsecutive factor satisfies $(1+q)^2(1+q^2)=(1+q)(1+q+q^2+q^3)$. Every resulting term has width $2h$. The omitted polynomial is divisible by $t^6$ in $K_lG_s$, so it contributes zero to the cumulative cutoff-four volume. This proves the comparison at every proper radius, including the two lengths $2d+2$ and $2d+4$ needed by the dynamic run reduction. [Kernel coefficients](../WangSorting/AlternatingKernel.lean) · [Positivity](../WangSorting/AlternatingSign.lean) · [Original word statement](../WangSorting/AlternatingWords.lean)
