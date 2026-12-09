# Fixed-weight sorting at cutoff four and radius three

**Theorem.** Let $y$ be any binary word of length $n\ge7$ and weight $w$. Write $V_4(y,3)$ for the number of words within Hamming distance three of $y$ with at most four linear changes. Then
$$
V_4(y,3)\le V_4(1^w0^{n-w},3).
$$
The proof below reduces all lengths to a finite exact computation. A second computation counts ordinary words using the original linear cutoff and verifies every volume in the finite certificate. The infinite case with at least ten cyclic changes and $n\ge23$ also has a Lean proof. [Finite certificate](../checks/four_radius_three.cpp) · [Lean theorem](../WangSorting/RadiusThreeEdge.lean)

## Changes and run lengths

Closing a nonempty word into a circle adds one change exactly when the linear change count is odd. Thus the cutoff four is equivalent to at most four cyclic changes. Simultaneous cyclic rotation preserves the distances and the admissible candidate words. Let $m$ be the number of cyclic changes of the center. It is even. A center with $m=0$ or $2$ is a cyclic rotation of its sorted word. Each bit flip alters the status of at most two edges. Consequently $m\ge12$ gives volume zero.

It remains to consider $m=4,6,8,10$. Start at the first bit of any one-run and read the positive cyclic run lengths $L_1,\ldots,L_m$, starting with ones. Every center has such a representation. Each symbol has at least two runs and each run contains at least one bit. In particular both sorted runs have length at least two. Both weights and all cyclic cuts are covered by this representation.

## Affine dependence on long runs

Set $b_i=\min(L_i,4)$ and call the runs with $b_i=4$ long. Think of a Hamming neighbor as its set of at most three flipped positions. A long run contains an unflipped position. Record its consecutive flipped prefix and suffix, of lengths $p,s\ge0$, and the lengths and order of its interior flipped blocks. An interior flipped block is separated from both ends by unflipped positions, possibly after a flipped prefix or before a flipped suffix. Its two boundary edges were originally flat. It therefore adds exactly two changes. For each short run record its whole flip mask. These data specify which endpoints are flipped, so the effect on every edge joining different runs is fixed.

Two interior blocks in the long runs add four changes. The remaining flip budget is at most one bit. For a center with $m\ge4$ this leaves at least $m+4-2>4$ changes. For the sorted center, whose two runs have length at least two, a single flipped bit on its own cannot reduce the number of changes. Its incident edges are disjoint from the two interior blocks' boundary edges because the blocks are separated from other flipped bits. The resulting count is at least six. Thus any admissible pattern has at most one interior block among the long runs, for both the original and sorted centers. If $m\ge8$, even one interior block is impossible, since the other two flips leave at least $m+2-4>4$ changes.

When there is no interior block, the recorded pattern has a unique placement in every long run. Its prefix and suffix are separated since $L_i\ge4>p+s$. When a single interior block has length $j$ in run $i$, its two gaps to the recorded end blocks are positive integers adding to $L_i-p-s-j$. Hence the number of placements is
$$
L_i-p-s-j-1.
$$
This formula includes zero placements when only one separating position is available. It stays nonnegative for all $L_i\ge4$ because $p+s+j\le3$. The positions within the other long runs are fixed. The number of changes after the flip depends only on the recorded pattern, since each separating gap is positive. This gives an exhaustive disjoint count by patterns. Crucially, a putative pattern with zero placements at $L_i=4$ is included in this formula and its unit extension detects its slope.

It follows that, as the lengths with $b_i=4$ vary independently, $V_4(y,3)$ is jointly affine with nonnegative slopes. Here jointly affine means a constant plus a sum of terms $a_i(L_i-4)$, without products of lengths. When $m\ge8$ all these slopes vanish. The same pattern argument applies to the two runs of the sorted center. If a length $L_i$ can increase, the sorted run of the corresponding color already has at least four positions at the base profile. The sorted lengths are sums of the input run lengths, so the sorted volume is jointly affine on the same domain and its slopes are nonnegative.

## Finite certificate

For a fixed capped profile $b$, let $D$ be the sorted volume minus the original volume. The affine identity gives
$$
D(L)=D(b)+\sum_{i:b_i=4}(L_i-4)\bigl[D(b+e_i)-D(b)\bigr].
$$
For four and six runs the certificate checks the base gap and each relevant unit difference. For eight and ten runs only the base is needed, since the original slopes vanish and the sorted slopes are nonnegative. A capped profile with total length at most six cannot hide a proper input of length at least seven. Indeed, if any length were capped, the base would already have length at least $4+(m-1)\ge7$.

| Cyclic runs | Tested base profiles | Smallest base gap | Tested unit differences | Smallest difference |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 241 | 0 | 256 | 4 |
| 6 | 4,095 | 0 | 6,144 | 13 |
| 8 | 65,536 | 5 | 0 | — |
| 10 | 1,048,576 | 61 | 0 | — |

The checker iterates all ordered profiles in $\{1,2,3,4\}^m$, omitting only base lengths below seven. It generates each zero-, one-, two- and three-position flip set and counts it when the resulting word has at most four cyclic changes. For ten runs a shorter equivalent count is available. All three flips must each erase two changes, with six distinct affected edges. This requires three pairwise nonadjacent vertices, each originally surrounded by opposite bits, and those conditions suffice. Those vertices are precisely singleton runs. Two singleton vertices are adjacent precisely when their runs are consecutive in the cyclic run order. At ten runs the checker uses this count.

With `--cross-check`, a second enumeration reads the center from left to right. It records the last candidate bit, its accumulated linear changes up to four, and its Hamming distance up to three. Appending either candidate bit updates those two counts directly. At the end their state counts sum to Wang's original volume. This replay verifies every tested center and sorted center, including all ten-run profiles and all unit extensions. It also compares the affine formula to direct counts on 2,048 longer profiles with several lengths varying simultaneously. The table and the affine argument prove the theorem.

Reproduce with a C++17 compiler (Clang or GCC) from the repository root.

```sh
c++ -std=c++17 -O2 -Wall -Wextra -pedantic checks/four_radius_three.cpp -o /tmp/wang-four-r3
/tmp/wang-four-r3 --cross-check
```

The same affine calculation gives a short exact expression for the sorted volume. Write $h=\min(w,n-w)$ and assume $h\ge2$ and $n\ge7$. The count is $17n-62$ for $h=2$, $19n-76$ for $h=3$, and $19n-79$ for $h\ge4$. For sorted two-run lengths $(2,4)$ and $(2,5)$ the direct counts are $40$ and $57$. For $(3,4)$ and $(3,5)$ they are $57$ and $76$. For $(4,4)$, $(4,5)$ and $(5,4)$ they are $73$, $92$ and $92$. These base and unit counts determine the formula by the same run-length argument, which applies at shorter base lengths as well.

## Kernel-checked part

The Lean theorem `volume_extremal_bound` holds for every even cutoff $k$. If the center has $m=k+2d$ cyclic changes, then $V_k(y,d)\le\binom{k+2d}{d}$. Indeed an accepted mask must use all $d$ flips, expose $2d$ distinct boundary edges, and have all those edges originally changing. Its $d$ indices therefore form a subset of the old change edges. At $k=4,d=3,m=10$ this gives an upper bound of $120$. The verified radius-two lower bound for the sorted center is $6n-15$, and volume increases with radius. This proves `radius_three_many_changes` for $n\ge23$ and $m\ge10$. The joint affine counting argument and finite table above are checked by mathematical reasoning and reproducible programs. A separate run-dependent certificate now proves the complete radius-three theorem in Lean. [Full Lean theorem](../WangSorting/FormalRadii.lean) [Lean source](../WangSorting/RadiusThreeEdge.lean) · [Sorted lower bound](../WangSorting/FourSortedLower.lean)

## Radius convention in the deletion calculation

In the two-coordinate recurrence the smaller radius is $d-1$ when the enlarged word is evaluated at $d$. The count of cutoff-three words around $y00$ whose last bits agree uses radius $d$. For $y=11000$, direct counting gives that agreeing-ending count as $15$ at $d=2$ and $26$ at $d=3$. The companion count $V_3(y,d-1)$ is respectively $6$ and $15$. Thus the proposed bound using $V_3(y,d-1)\le |y|+1$ applies to the increment ending at radius two. The radius-three proof above uses the run-length argument. [Two-coordinate recurrence](two-bit-recurrence.md)

For the deletion induction itself, any nonconstant circular center can be rotated so that its final two symbols are $01$, leaving a rooted prefix $y$. Deleting them subtracts one from each color count. The sorted prefix $1^u0^z$ followed by $01$ is a rotation of $1^{u+1}0^{z+1}$. This use of rotation relies only on the even cutoff four. The agreeing-ending count uses the specified rooted prefix and the odd cutoff three, so arbitrary rotations of that prefix cannot be substituted. If a bound is available only for $u\le z$, complement the full center first when necessary and then choose the $01$ seam. For an enlarged radius of three the increment still requires the agreeing-ending bound at three and the companion at two.
