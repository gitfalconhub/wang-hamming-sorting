# Cutoff four at Hamming radii three, four, and five

**Theorem.** For $d\in\{3,4,5\}$, every length $n>2d$, and every binary center of that length, grouping all its ones in a single block weakly increases the number of words within distance $d$ that have at most four ordinary linear bit changes. The proof combines the [short-run theorem](short-run-audit.md) and an exhaustive exact computation. The computation described here is implemented in C++17.

Lean now verifies all three radii using a separate cap depending on the number of runs and an exact integer evaluator. [Lean proof and reproduction notes](formal-run-core.md)

If a center has more than $4+2d$ circular changes, its ordinary volume is zero: each flipped bit reduces the number of circular changes by at most two, and the ordinary and circular cutoff-four conditions agree. Constant centers are already sorted. For every remaining pattern, cap each circular run length at $\max(1,d-2)$. If the capped length is at least $2d+1$, verify the gap there, then extend its runs to the target; the short-run theorem bounds every extension below by its predecessor's gap. If the cap gives length below $2d+1$, start those comparisons at an intermediate length exactly $2d+1$. Complementary candidate pairs split evenly at that length, giving the same volume for every center. This justifies including the equality boundary $n=2d+1$ and omitting smaller lengths from the finite count.

The table counts proper ordered run-length profiles and their representatives under cyclic rotations, reflection and bit exchange, for both possible initial bits taken as equivalent. Distinct even run counts have separate orbits. A gap is the sorted count minus the tested count. The last column omits the automatic midpoint length $2d+1$.

| Radius | Circular runs | Ordered profiles | Representatives | Midpoint representatives | Minimum gap | Minimum above midpoint |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 8 | 1 | 1 | 0 | 5 | 5 |
| 3 | 10 | 1 | 1 | 0 | 61 | 61 |
| 4 | 6 | 42 | 8 | 3 | 0 | 12 |
| 4 | 8 | 255 | 29 | 1 | 0 | 18 |
| 4 | 10 | 1,024 | 78 | 0 | 26 | 26 |
| 4 | 12 | 4,096 | 224 | 0 | 184 | 184 |
| 5 | 4 | 5 | 2 | 1 | 0 | 16 |
| 5 | 6 | 561 | 68 | 13 | 0 | 27 |
| 5 | 8 | 6,516 | 491 | 9 | 0 | 34 |
| 5 | 10 | 59,048 | 3,209 | 1 | 0 | 60 |
| 5 | 12 | 531,441 | 22,913 | 0 | 80 | 80 |
| 5 | 14 | 4,782,969 | 173,088 | 0 | 435 | 435 |

Every smaller positive even run count omitted from the table had zero proper capped profiles. The three radii give respectively **2, 5,417, and 5,380,540** ordered profiles, represented by **2, 339, and 199,771** cases. Every representative above the midpoint length had positive gap. This strict observation concerns only the tabulated core; the unbounded theorem asserts weak inequality.

## Reproducing the counts

The primary counter processes the center from left to right. Its states are the candidate's last bit, its number of ordinary linear changes from zero through four, and its Hamming distance from zero through $d$. At each position the actual symbol of the candidate determines both increments. The computation uses integer arithmetic and includes every word with the required cutoff and distance. At maximum checked length 42, even the total number of unfiltered candidates, $2^{42}$, fits in the 64-bit count type.

The program generates each circular length profile up to rotation, then compares all reflected rotations to retain one dihedral representative. Its period gives the exact orbit size. An independent composition recurrence counts all ordered profiles by total length, checking both unrestricted orbit coverage and proper-length coverage. For a second word-count method, the checker enumerates all zero-, two-, and four-element circular boundary sets and both complementary phases. It verifies every distinct sorted count this way and replays the ordinary counts for all lengths through 12 and a deterministic sample at larger lengths.

Run the checks from the repository root.

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror checks/capped_radii.cpp -o /tmp/capped-radii
/tmp/capped-radii
c++ -std=c++17 -O3 -Wall -Wextra -Werror checks/radius_five_cyclic.cpp -o /tmp/five-cyclic
/tmp/capped-radii --records > /tmp/five-linear.txt
/tmp/five-cyclic --records > /tmp/five-cyclic.txt
cmp /tmp/five-linear.txt /tmp/five-cyclic.txt
~~~

The optional argument `--records` emits every proper radius-five ordered profile with its ordinary and sorted counts, using run length minus one as the ternary digit and the first run as the most significant digit. The SHA-256 digest of this ordered stream is `49210ba8d2c14765f5e31302ee120616ae48b85df569b53d3123588286b5c3a2`. A separately written cyclic transfer counter enumerated every ordered profile directly. The two programs’ complete radius-five streams matched byte for byte across all 5,380,540 records and 95,273,724 bytes. [Linear counter](../checks/capped_radii.cpp) · [Independent cyclic counter](../checks/radius_five_cyclic.cpp) · [Lean verification of both radius-three bases](../WangSorting/CappedExamples.lean)
