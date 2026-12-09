# The insertion increment at cutoff four

Retain the notation of the [cutoff-two proof](cutoff-two.md). Write $I(s)=1$ if $s\le -q$ or $s\ge b+q$, and $I(s)=0$ otherwise. The smaller word has length $N$ and rooted boundary heights $S_0,\ldots,S_{N-1}$. The larger word is obtained by prepending $01$. Count the larger word at radius $d$ and the smaller word at radius $d-1$, using zero volume at a negative radius.

At cutoff four admissible nonconstant words are represented by an unordered pair or quartet of distinct circular boundaries and a choice of phase. The two phases are complementary, so at most one qualifies. At fixed $b,q$ the constants cancel between the two lengths. The exact increase in volume is

$$
\begin{aligned}
I(1) &+ \sum_j \bigl[I(S_j)+I(S_j-1)\bigr]\\
 &+\sum_{i<j} I(1+S_j-S_i)\\
 &+\sum_{i<j<\ell} \bigl[I(S_i-S_j+S_\ell)+I(S_i-S_j+S_\ell-1)\bigr].
\end{aligned}
$$

The first line counts pairs involving the new boundaries $A,C$. In a quartet using both $A,C$, choose the arcs $A$ to $C$ and $i$ to $j$. Their total increment is $1+S_j-S_i$. For a quartet using just one new boundary, choose the arcs from that boundary to $i$ and from $j$ to $\ell$. Replacing $A$ by $C$ decreases their total by one. All pairs and quartets entirely on old boundaries retain their scores.

**Open step.** Does the walk that takes all down-steps first maximize this entire displayed expression? A proof would give fixed-weight sorting at cutoff four by the same deletion induction. The cutoff-two proof already handles the first line. Some terms in the other two lines can move in the opposite direction.

For example take the smaller word $1001$, with rooted heights $(0,-1,0,1)$, and sorted smaller word $1100$. At larger length six and radius two, the terms in order are $(1,2,3,5,3,2)$ and $(1,3,4,3,2,3)$, respectively. The shifted pair count favors $1001$ by two. The complete increment ties at 16. All 31,514 insertion identities and full increment comparisons tested through larger length 14 passed, exhausting the rooted smaller words with at least as many zeros as ones and every allowed radius for $5\le n\le14$. These finite comparisons leave the general inequality open. [Reproduce the counts](../checks/four_boundary.py)

The original-word identity for a radius increase from $d$ to $d+1$ is checked in Lean. The extremal inequality for the full expression remains open. [Lean identity](../WangSorting/FourVolume.lean) · [Radius-two proof](four-radius-two.md)
