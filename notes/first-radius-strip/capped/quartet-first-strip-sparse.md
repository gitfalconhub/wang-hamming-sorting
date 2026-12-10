# First-radius-strip certificate with few nonunit peers

Take an alternating circular profile with $m=2p\ge 8$, marked run of length one, and peer lengths $1\le L_i\le d=p+1$. Suppose its old excess $E=n-m\ge 3$. The pure marked increment from four distinct changed runs has positive sorted-minus-alternating difference if there are at most six nonunit peers. The only length bound on those peers is the original cap, and the number of unit peers is arbitrary. This includes the cases with $E>7$ and arbitrarily many unit runs.

## Length cap for the computation

In the [signed subset expansion](quartet-five-layers.md), the empty-subset term is independent of all lengths. Any nonempty contributing subset has cardinality at least $p-3$, and its numerator is divisible by $q$. The sorted all-small branch also cannot contribute in the first strip: its cardinality must be at least $2p-2>p$, which alone puts its weight above radius minus one. Any peer of length at least five forces the weight of a containing subset of size at least $p-3$ to be at least $p+1=d$. Such a subset contributes zero. Thus clipping each peer length to five preserves the difference exactly. The clipped profile is still capped because $d\ge5$. If clipping changes the profile, its clipped excess is at least four. If it makes no change, the old excess is at least three.

For future positivity checks one may also round every length-four peer up to five. A term containing a length-four peer has weight at least $|S|+3$. It can contribute only at $|S|=p-3$ and residual radius one, where its coefficient is nonnegative. Replacing the peer length by five makes this term vanish, while terms omitting all such peers keep their value. The result is a lower bound on the original slope, so lengths $1,2,3,5$ suffice for a proof of positivity. The existing certificate evaluates all five clipped lengths. Lean checks the one-sided reduction for supported subset coefficients. [Lean source](../lean/QuartetFirstStrip.lean)

## Exact sorted increment

Let $h_0$ count nonunit peers of the mark's color and $t_0$ count its length-two peers. In the sorted trace, the empty-subset contribution is $g(p)=p(2p^2+1)/3$. Every surviving nonempty term is homogeneous of the mark's color. To see this, use the three lowest sorted branches in the [shortest-peers calculation](quartet-adversary-shortest-peers.md#the-sorted-trace-through-degree-four) and the [upper-layer table](quartet-five-layers.md#sorted-contributions-to-the-three-upper-layers). A subset of size $p-j$ and excess $e$ leaves residual radius $j+1-e$. The surviving coefficients are therefore as follows.

| Size | Excess zero | Excess one |
| --- | ---: | ---: |
| $p-3$ | $-4$ | $-1$ |
| $p-2$ | $2p-8$ | $-1$ |
| $p-1$ | $2p-4$ | $0$ |

All other coefficients vanish. If $a$ peers of this color are omitted, the excess-zero count is $\binom{p-1-h_0}{a-h_0}$, since all nonunits must be omitted. The excess-one count is $t_0\binom{p-1-h_0}{a+1-h_0}$, since exactly one chosen peer has length two. A negative lower argument gives zero. The resulting correction to $g(p)$ is
$$
\begin{cases}
-2p,&h_0=0,\\
-2p-t_0\binom{p-1}{2},&h_0=1,\\
-4-t_0(p-2),&h_0=2,\\
-t_0,&h_0=3,\\
0,&h_0\ge4.
\end{cases}
$$
This is polynomial in $p$ of degree at most two. The sorted increment is thus cubic throughout the first strip, including the smallest admissible $p=4$. [QuartetSparse.lean](../lean/QuartetSparse.lean) verifies the kernel coefficient reductions, the finite-set counts, the correction formula, and the vanishing of the fourth finite difference of the sorted closed form.

## Covering all unit gaps from finite checks

Retain the mark and the $h$ nonunit peers, in order, along with their colors. Each gap then has $2x_i+\delta_i$ unit runs, with $\delta_i=1$ precisely when its endpoints have the same color. Put $p=p_0+\sum_i x_i$, where $2p_0$ is the number of runs at $x=0$. Only the orthant $\sum_i x_i\ge \max(0,4-p_0)$ is needed. Every point in that orthant dominates a baseline vector $b$ with $\sum_i b_i=\max(0,4-p_0)$.

The alternating increment is a polynomial of total degree at most four in the $x_i$. Each added pair of opposite unit colors has pure transfer $qI+R$, where $R$ is divisible by the change variable. The binomial expansion in each gap has terms $\binom{x_i}{\alpha_i}q^{x_i-\alpha_i}R^{\alpha_i}$, with $\sum_i\alpha_i\le4$. The common factor $q^{\sum_i x_i}$ is canceled against the radius shift for the cumulative coefficient. This leaves a fixed integer coefficient of each Newton basis product, even when some normalized terms have negative powers of $q$.

The fourth-degree Newton coefficients have the correct sign in every skeleton. In a translated orthant, select the four factors $R$ prescribed by a degree-four multi-index, keeping all baseline factors. Only the one-switch coefficient of each $R$ can contribute. Its coefficients are nonnegative, and all other factors use their zero-switch terms. The zero-switch marked increment is $-q(1-q)$ on the mismatching state and zero otherwise. It cancels the cumulative factor $1/(1-q)$ and leaves a nonpositive alternating coefficient. The cubic sorted increment has zero fourth differences, so the differences of these two increments have nonnegative coefficients of degree four.

For the small-skeleton certificate, the checker also evaluates those degree-four coefficients directly. It enumerates the clipped lengths $2,3,4,5$ independently for each of the $h$ nonunit peers, and both colors independently. For each baseline it evaluates the alternating transfer at every offset vector of total degree at most four, and computes each finite difference with integers. It separately compares the sorted closed form with the ordinary rolling transfer at five totals per skeleton. A positive constant coefficient and nonnegative higher coefficients prove positivity at every nonnegative integer offset from each baseline.

| Nonunit peers | Clipped skeletons with excess at least three | Baselines | Newton coefficients | Minimum constant |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 4 | 14 | 210 | 8 |
| 2 | 60 | 315 | 11,025 | 7 |
| 3 | 512 | 2,240 | 156,800 | 7 |
| 4 | 4,096 | 9,216 | 1,161,216 | 23 |
| 5 | 32,768 | 37,888 | 7,956,480 | 41 |
| 6 | 262,144 | 262,144 | 86,507,520 | 44 |

The least coefficient, including the nonconstant coefficients, was zero for each row. All 95,793,251 inequalities passed. Run the [checker](quartet-first-strip-sparse.cpp) from this directory. [Six-peer replay](quartet-first-strip-sparse-h6.log)

```sh
clang++ -std=c++20 -O3 -Wall -Wextra -Werror quartet-first-strip-sparse.cpp -o /tmp/wang-quartet-first-strip-sparse
/tmp/wang-quartet-first-strip-sparse 1 6 3
```

The written reduction and exact computation establish this family for the pure four-distinct-run term. The checker and the transfer-to-word argument are not part of the Lean module.

## Seven longer peers

The one-sided length reduction eliminates four from the alphabet. The argument for the top-degree Newton coefficients eliminates degree four from the finite check. Reversal fixes the marked run and permutes the gap coordinates, so one may check one representative per pair of reflected skeletons. With seven longer peers, the exact checker covers 279,936 skeletons using 140,616 reversal representatives. The 46,189,440 coefficient inequalities, counted before reversal, all passed. The smallest constant coefficient is 44 and the smallest coefficient among the checked degrees is 4. The result covers any number of one-bit runs and any proper capped profile with seven longer peers.

~~~sh
clang++ -std=c++20 -O3 -Wall -Wextra -Werror quartet-first-strip-sparse.cpp -o /tmp/wang-rounded-strip
/tmp/wang-rounded-strip 7 7 3 3 --round-four
~~~

The checker also accepts a final argument of 3. In this mode it checks only the coefficients of degrees zero through three, using the fourth-degree proof above, and keeps one representative per reflection orbit. Reflections preserve the pure trace because every pure factor is an affine function of $X_b=(I+tJ)D_b$, where $J$ swaps the two states. All such factors are conjugate to their transposes by the same matrix $I+tJ$. The marked factor remains in place while reversal permutes the gap coordinates, so individual Newton coefficients of a reflected skeleton are the same after that permutation.
