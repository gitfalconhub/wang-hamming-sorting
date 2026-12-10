# Exact interval certificate for small first-strip profiles

Write $m=2p$, $d=p+1$, and let $h$ be the number of unmarked runs longer than one. Keep the mark at length one. By the [clipping proof](quartet-first-strip-sparse.md#length-cap-for-the-computation), the pure four-distinct-run slope is unchanged when every peer length is replaced by its minimum with five.

For a fixed placement of the $h$ longer runs, each unknown peer length is in $[2,5]$ and every other peer length is one. A box consists of a subset of the longer peers fixed to exact lengths, with the rest still allowed to range over $[2,5]$. For each subset $S$ of peers, let $\ell_S,u_S$ be the minimum and maximum of its length sum on this box. Its residue $r=d-\sum_{i\in S} L_i$ lies in $[d-u_S,d-\ell_S]$. The signed coefficient $c_S(r)=[q^r]R_S(q)/(1-q)^4$ is zero at negative residues and at zero. The box receives the exact integer lower bound

$$
\frac{p(2p^2+1)}{3}
+\sum_{p-3\le |S|\le p} \min_{\max(0,d-u_S)\le r\le \max(0,d-\ell_S)} c_S(r).
$$

The [subset support proof](quartet-five-layers.md) accounts for all terms. Subsets of size at least $p+1$ leave residual radius at most zero. For any completion of a box, each subset's contribution is at least its individual minimum. A positive box bound therefore covers every completion. If the bound is nonpositive, the checker fixes one unknown coordinate in each of the four child boxes. Once all coordinates are fixed, the bound equals the exact sum.

| Half the run count $p$ | Longer peers $h$ | Placements | Positive boxes | Splits | Minimum bound |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 7 | 1,716 | 4,401 | 895 | 1 |
| 8 | 7 | 6,435 | 21,126 | 4,897 | 1 |
| 8 | 8 | 6,435 | 9,027 | 864 | 1 |
| 9 | 7 | 19,448 | 83,054 | 21,202 | 1 |
| 9 | 8 | 24,310 | 41,779 | 5,823 | 1 |
| 9 | 9 | 24,310 | 25,996 | 562 | 1 |
| 10 | 7 | 50,388 | 264,411 | 71,341 | 1 |
| 10 | 8 | 75,582 | 156,876 | 27,098 | 1 |
| 10 | 9 | 92,378 | 108,287 | 5,303 | 1 |
| 10 | 10 | 92,378 | 93,332 | 318 | 1 |

Combined with the six-longer-peer certificate and the proof for at most $p-2$ unit peers, these rows cover all proper capped first-strip profiles with $4\le p\le 10$.

## Grouped bounds through 26 runs

Fix the positions $H$ of all longer peers. For each subset $S$ in the original formula, its shifted coefficient depends on the longer lengths only through the summed excess on $S\cap H$. For each fixed intersection $I=S\cap H$, add all terms with this intersection before taking a minimum. The group for $I=\varnothing$ is constant. Every other group has an integer excess at least $|I|$ and vanishes at excess four or greater. Its minimum over $|I|,\ldots,3$ and zero is a lower bound valid at all its longer lengths. Adding the group bounds and the empty-subset reserve proves strict positivity whenever the result is positive. In these checks each bound is positive on the entire placement without fixing any longer lengths. Reflection through the marked run supplies the equivalence between reverse placements.

| Half-run count | Longer-peer counts | Placement representatives | Least lower bound |
| ---: | :--- | ---: | ---: |
| 11 | 8–11 | 601,888 | 794 |
| 12 | 8–12 | 2,578,886 | 1,028 |
| 13 | 8–13 | 10,627,866 | 1,298 |

The group calculation independently closes the finite band between the earlier 20-run result and the analytic proof starting at 28 runs. The certificate with at most seven longer peers and the proof for at most $p-2$ unit peers cover the other longer-peer counts. All 10,920 nonzero subset rows through $p=10$ agree between the normalized Python and C++ transfers. Lean checks the inference from group bounds to the full sum and the use of a finite table with a vanishing tail. [Grouped checker](check_first_strip_grouped.cpp) · [Lean proof](../lean/GroupedFirstStrip.lean)

~~~sh
clang++ -std=c++20 -O3 -Wall -Wextra -Werror check_first_strip_grouped.cpp -o /tmp/wang-grouped-strip
/tmp/wang-grouped-strip 11 8 11
/tmp/wang-grouped-strip 12 8 12
/tmp/wang-grouped-strip 13 8 13
~~~

Run `python3 -B check_first_strip_intervals.py 7 7` from this directory to reproduce the first row. The interval reductions and checks here are computer-assisted. Lean checks the length clipping for the supported subset expansion. [Integer checker](check_first_strip_intervals.py) · [Lean source](../lean/QuartetFirstStrip.lean)
