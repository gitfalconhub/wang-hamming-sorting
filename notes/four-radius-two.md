# Fixed-weight sorting at cutoff four and Hamming radius two

**Theorem.** For every binary center of length $n\ge5$, grouping its ones together weakly increases the number of words within distance two that have at most four linear bit changes. The restriction $n\ge5$ is exactly the proper-radius condition here. No assumption on the positions or number of ones is needed.

Close the word into a circle. The circular change count is the linear count rounded up to the next even number, so the cutoff-four admissible sets coincide. Denote the number of circular change edges in the center by $m$. Every neighbor within distance two is uniquely specified by the set of zero, one or two vertices to flip. If a flip set has edge boundary of size $e$, meeting $t$ old change edges, the new center has $m+e-2t$ changes. An isolated vertex has boundary size two. Two nonadjacent vertices have boundary size four, while two adjacent vertices have boundary size two. In the last case the boundary consists of the two outer edges.

For $m=0,2$, the center already agrees with a rotation of the sorted one, so the volumes coincide. Otherwise both symbols occur at least twice. Let their counts be $w,z$. The sorted center has two changes. A flip set is excluded only when it is two nonadjacent vertices, each of whose incident edges is flat. There are $n-4$ such interior vertices and precisely $(w-3)_++(z-3)_+$ adjacent pairs among them, with $a_+=\max(a,0)$. Hence the sorted volume is
$$
1+n+\binom n2-\binom{n-4}2+(w-3)_++(z-3)_+\ \ge\ 6n-15.
$$

Suppose $n\ge10$. Classify each vertex by the number of incident change edges. If $s$ vertices have two, exactly $B=2m-2s$ have one, by counting edge ends. The two-edge vertices are precisely the singleton runs, so $s\le m$.

* For $m=4$, at least one run has length greater than one, so $0\le s\le3$. The empty set is admitted. Exactly $s+B$ singletons qualify. Every admitted nonadjacent pair either contains a two-edge vertex or consists of two one-edge vertices. There are at most $s(n-1)-\binom{s}{2}+\binom{B}{2}$ such pairs. To admit an adjacent pair at least one outer edge must be a change edge, and each change edge can be outer for only two such pairs, giving at most eight. The resulting upper bounds for $s=0,1,2,3$ are respectively $45,n+30,2n+18,3n+9$. Each is at most $6n-15$.
* For $m=6$, the empty set is excluded. Exactly $s$ singleton flips qualify. A qualifying nonadjacent pair consists of two two-edge vertices or a two-edge and a one-edge vertex. A qualifying adjacent pair has **both** outer edges changing. Its clockwise first outer edge identifies it uniquely, so there are at most six. Thus the volume is at most $s+\binom{s}{2}+s(12-2s)+6\le32$ for all $s=0,\ldots,6$.
* For $m=8$ both flipped vertices must have two change edges and be nonadjacent. The volume is at most $\binom82=28$.
* For $m\ge10$ even two flips remove at most four changes, so the volume is zero.

These comparisons prove the assertion for every $n\ge10$. For $5\le n\le9$, the supplied exact enumeration checks all 992 centers and all their zero-, one-, or two-flip neighbors against the ordinary linear-change cutoff. Its sorted-volume rows by increasing weight are

| Length | Sorted volumes by weight |
| --- | --- |
| 5 | 16, 16, 16, 16, 16, 16 |
| 6 | 22, 21, 22, 21, 22, 21, 22 |
| 7 | 29, 26, 28, 27, 27, 28, 26, 29 |
| 8 | 37, 31, 34, 33, 33, 33, 34, 31, 37 |
| 9 | 46, 36, 40, 39, 39, 39, 39, 40, 36, 46 |

The [Lean theorem in Wang’s original coordinates](../WangSorting/FourRadiusTwo.lean) combines the large-length argument with a [kernel-checked finite certificate](../WangSorting/FourSmall.lean) for lengths five through nine. It proves the fixed-weight sorting comparison for all proper radii at most two. The sorted ball is trivially full at radii zero and one, since flipping one bit adds at most two circular changes. Proving the cutoff-four comparison for all radii requires further work. [Finite check and formula replay](../checks/four_radius_two.py) · [Wang's Remark 4](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint)

[Original-definition adapter](../WangSorting/FourCases.lean) · [Upper bound](../WangSorting/FourUpper.lean) · [Sorted-center lower bound](../WangSorting/FourSortedLower.lean)
