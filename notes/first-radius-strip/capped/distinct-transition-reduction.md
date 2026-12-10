# A four-distinct-run reduction for the neutral singleton slope

Let $L=(1,L_1,\ldots,L_{m-1})$ be a positive even circular run profile, $n=\sum_i L_i$, and $2d<n$. Write $G_k$ for the sorted-minus-original ball count at cutoff $k$. We compare the profile with its marked run increased to length two. Use the [neutral transfers](../neutral-cubic-growth.md) and the [nonnegative restoration correction](../cutoff-two-growth.md#consequence-for-cutoff-four).

The neutral transfer for a run of color $b$ and length $L$ is
$$
B_{b,L}=D_{b,L}+tU_L(q)O_b(q)+t^2qU_{L-1}(q)I.
$$
Here $D_{b,L}$ has the entries 1 at the matched state and $q^L$ at the mismatched state. The off-diagonal $O_b$ weights a change by $q$ when its arrival state differs from $b$, and by 1 otherwise. Put $A_{b,L}=D_{b,L}+tU_L(q)O_b(q)$. We call $A$ the transfer with at most one change in the block. The restriction to one change includes the entry edge of that block, even when sorting has put two blocks of the same color next to one another.

## Removing the scalar contributions

In the degree-four coefficient of a trace, either four distinct factors contribute degree one, one factor contributes degree two and two others degree one, or two factors each contribute degree two. The term with two degree-two factors is order-independent because those factors are scalar and the remaining degree-zero factors are diagonal. It cancels in the sorting gap at each marked length. The general three-term coefficient split is kernel-checked in ScalarTrace.lean.

For one degree-two factor, erase its run. Its scalar multiplier $qU_{L-1}$ multiplies the degree-two trace difference of the remaining $A$ factors. That difference is exactly the ordinary cutoff-two gap enumerator. Indeed the zero-change factors for the actual run powers and the $A$ factors agree, as do their one-change factors. In the exact two-change coefficient, any correction contained entirely in one factor is diagonal, with only diagonal factors to its left and right. Such terms cannot depend on the order. The zero-change traces also cancel. This reasoning still applies when deleting the run creates adjacent blocks of the same color because ordinary transfers multiply across those blocks.

If the erased block is a peer of length $L\ge2$, let $B$ be the old residual center of length $N=n-L$. The new residual center is a single insertion in $B$. Taking the cumulative coefficient through radius $d$ of the scalar multiplier converts its contribution into
$$
\sum_{i=0}^{L-2}\bigl(G_2(B^+,d-1-i)-G_2(B,d-1-i)\bigr).
$$
The old and new signed radius profiles are antisymmetric about $(N-1)/2$ and $N/2$, respectively. Cutoff-two insertion gives the pointwise comparison on the old left half. The reflected-window lemma compares their windows since $2(d-1)\le N-1+(L-2)$, which follows from $2d<n$. The insertion may be rotated to the seam since the cutoff is even. Lean checks the signed window comparison.

If the erased block is the mark, the contribution is absent at length one and becomes $q G_2$ in cumulative form at length two. Its value is $G_2(B,d-1)\ge0$ for the common residual center. A negative shifted radius gives zero, and otherwise the shifted radius is proper.

Thus only the slope of the exactly-four-change term of the $A$-products needs a new sign proof. The rest of the neutral expression, including its degree-two part, contributes nonnegatively by cutoff-two insertion. The statement is conditional on the sign of the distinct-run term. It does not assert that sign universally.

## An explicit formula for the remaining term

Choose a quartet $Q$ of distinct runs and a starting candidate phase. Starting before the mark, toggle the phase at every run in $Q$, and write $a_i$ for the phase after the entry to block $i$. Let
$$
h_Q=\sum_{i\notin Q} L_i\,\mathbf 1_{a_i\ne b_i}+\sum_{i\in Q}\mathbf 1_{a_i\ne b_i},
\qquad P_Q(q)=\prod_{i\in Q}U_{L_i}(q).
$$
The corresponding trace term is $q^{h_Q}P_Q(q)$. Evaluate the expression in the two orders, original and grouped by color, while keeping each block's label and multiplying all factors in its corresponding order.

- If the mark is in $Q$, replacing $U_1$ by $U_2$ changes this term by $q^{h_Q+1}P_Q$. Its contribution after dividing by $1-q$ is a ball count.
- If the mark is outside $Q$ and matched, there is no change. If it is outside $Q$ and mismatched, replacing $q$ by $q^2$ changes its cumulative contribution by $-[q^{d-h_Q}]P_Q$. This is a shell count with a negative sign.

Sum over quartets and the two phases, then subtract the original order from the grouped order. This is the exact distinct-run slope. The separate mark-mismatched shell contribution can be negative after sorting. For a concrete profile $(1,1,1,1,1,3,2,1)$ at $d=5$, the switched part is 13 and the fixed part is −3, giving 10. Grouping quartets just by their two color counts also fails to give separate signs. At $(1,1,1,3,1,1,1,3)$ and $d=5$, the group with two selected runs of each color contributes −7 while the total is 15.

The [decomposition checker](check_distinct_split.py) replays 630 proper capped examples using literal two-change words for each erased-block window. Run `PYTHONPATH=. python3.11 -B capped/check_distinct_split.py` from the parent `singleton` directory. The independent transfer scan found both the distinct-run and neutral slopes positive in 8,682,929 eligible comparisons through old length 24. Those finite comparisons leave the universal distinct-run sign open.
