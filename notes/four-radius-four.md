# Fixed-weight sorting at cutoff four and radius four

For every binary center of length $n\ge9$, placing its ones consecutively at the start weakly increases the number of radius-four neighbors with at most four linear changes. Both the Hamming radius and the change cutoff here equal four. The conclusion covers arbitrary weights, lengths and placements.

Closing a binary word into a circle rounds the linear change count up to the nearest even integer. At cutoff four the cyclic and linear tests therefore agree. Dihedral transformations of the indexed circle preserve the count, as does complementing both the candidate and the center. Write $m$ for the number of cyclic changes of the center. For $m=0,2$ the center is already sorted up to rotation. Each flipped bit alters at most two cyclic edges, so for $m\ge14$ every potential neighbor has more than four changes. The remaining cases are $m=4,6,8,10,12$.

## Reducing the lengths to finite cases

For $m=4,6,8,10$, write down the $m$ positive cyclic run lengths, starting with a one-run. Cap each length at five. Give every capped run with value five an independent nonnegative extension. The cutoff-four slope formula gives the sorted-minus-original gap after one unit extension as its previous gap plus

$$\sum_{j=0}^{3}\left(V_2(y^*,j)-V_2(y,j)\right),$$

where $y$ is the current center and $y^*$ its sorted equal-weight reference. Each summand is nonnegative by the cutoff-two sorting theorem since the base length is at least nine. Thus it suffices to check the first proper base in every cell. If a base has no extendible run and has length below nine, it contains no eligible center. The only improper base with an extendible run is $5,1,1,1$ up to symmetry; its first proper representative is $6,1,1,1$. [Slope proof](run-differences.md) · [Cutoff-two sorting proof](cutoff-two.md)

An alternative route uses the affine-in-long-runs result alone. For four runs the all-even factorization already proves the full inequality. For six and eight runs the independent Newton-coefficient checker verifies all first-difference slopes at radius four. For ten runs no error block strictly inside a long run can occur in an admissible neighbor. Such a block contributes two new changes, and with at most three flips outside that block the change count is at least $10+2-6=6$. With no interior block the original volume is constant as long runs are extended, while the sorted volume is nondecreasing by the positive placement counts. [Four-run factorization](six-fixed-runs.md#why-this-covers-all-placements-of-three-minority-bits) · [Newton coefficient checker](../checks/run_differences.cpp)

## The exact finite certificate

| Runs | Dihedral base representatives | Proper ordered cells | Excluded cells | Largest original base volume | Smallest sorted-minus-original gap |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 104 | 559 | 66 | 354 | 0 |
| 6 | 1,499 | 15,597 | 28 | 288 | 0 |
| 8 | 25,394 | 390,624 | 1 | 212 | 0 |
| 10 | 493,131 | 9,765,625 | 0 | 175 | 26 |

The checker traverses every ordered profile in $\{1,2,3,4,5\}^m$ and counts every dihedral orbit by its stabilizer. Proper and excluded ordered cells add to $5^m$ in every row. Rotating a profile by an odd number of runs exchanges the two bit labels; complement symmetry permits this. The primary count reads each full base representative using Wang’s ordinary linear jumps. Its state stores the last candidate bit, its accumulated jumps through four, and its Hamming distance through four. For each new site it explores both candidate bits.

The independent count enumerates all sets of at most four flips by their cyclic edge masks. Every sorted base and every four-, six- or eight-run representative is checked directly by both methods. For ten runs the flip-mask audit replaces each run length above three by three and compares against the unreduced linear count for **every representative**. This compression can also be seen from the conditions on a successful mask. Three flips must erase six distinct originally changing edges. Four flips exposing six edges must split into three blocks of lengths $2,1,1$, each bounded by originally changing edges. Four flips exposing eight edges must be pairwise nonadjacent and incident to at least seven originally changing edges. In the last case at most one flipped site lies in a nonsingleton run, so its exact length beyond two cannot affect adjacency to a chosen singleton. No other mask can reduce ten changes to four. [Reproducible checker](../checks/cutoff_four_radius_four.cpp)

## Twelve runs at arbitrary lengths

A word with twelve cyclic changes needs to lose at least eight to qualify. All four flips must have disjoint incident edges, and all eight edges must have been changing. Thus each flipped site is a singleton run, and the four selected run indices form an independent set on the twelve-cycle. There are at most $\binom84+\binom73=105$ possible sets. This counts separately the sets excluding and including one fixed vertex of the cycle.

Both bit counts of a twelve-run center are at least six. For the sorted reference, consider first the twelve-bit center $111111000000$. Among its $2^{12}$ possible neighbors, precisely 171 have at most four mismatches and four linear changes and also match the center at positions 2 and 9, numbering from zero. For any desired sorted run lengths $w,z\ge6$, insert $w-6$ copies of the matched one at position 2 and $z-6$ copies of the matched zero at position 9. The reference becomes $1^w0^z$. Corresponding candidates keep their distances and change counts, and deletion of these fixed inserted coordinates recovers the original candidate. Thus the sorted volume is at least 171, greater than the upper bound 105. The checker enumerates the 4,096 bit words for both twelve-run constants. This finishes every possible change count.

From the repository root, reproduce the complete finite table and the twelve-run bounds with

```sh
c++ -std=c++17 -O2 -Wall -Wextra -Werror -pedantic checks/cutoff_four_radius_four.cpp -o /tmp/wang-r4
/tmp/wang-r4
```

The all-length result combines the stated mathematical reductions with a finite exact C++ certificate. Lean now checks the full radius-four theorem with a smaller run-dependent reduction. [Lean theorem](../WangSorting/FormalRadii.lean)
