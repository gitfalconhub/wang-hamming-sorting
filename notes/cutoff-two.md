# Sorting any binary center at cutoff two

**Theorem.** Let a binary word have length $n$ and $w$ ones. Count the words that differ from it in at most $d$ positions and change bit at most twice between consecutive positions of the linear word. For every integer $0\le d<n/2$, the sorted center with $w$ consecutive ones maximizes this count among all centers with the same weight. This proves the $k=2$ case of Wang's Remark 4 for any number of runs. [Original question, Remark 4](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint)

## Count intervals using pairs of boundaries

Closing a binary word into a circle rounds its linear change count up to the nearest even integer. Consequently the nonconstant words with at most two linear changes are precisely the indicators of nonempty proper circular intervals. Each unordered pair of distinct boundaries gives two such words, one for each complementary arc. This also shows that rotating the center preserves its volume at this cutoff.

By complementing all bits if necessary, take the number of zeros $z\ge w$. Give each zero a step $+1$ and each one a step $-1$. Set $b=z-w$ and $q=w-d$. For an arc of signed sum $s$, putting ones on that arc and zeros elsewhere has distance $w+s$ from the center. The other orientation has distance $w+b-s$. The pair thus contributes exactly one word if

$$s\le -q\qquad\text{or}\qquad s\ge b+q,$$

and zero otherwise. The two tests are disjoint because $b+2q=n-2d>0$. Replacing $s$ by $b-s$ preserves the test, so we can choose either orientation. The two constant words contribute equally at all centers of the same weight.

## A walk that minimizes visits to two particular bands

Consider any walk $S_0=0,\ldots,S_N=b$ made of $u$ down-steps and $u+b$ up-steps. Let $S^*$ take all its down-steps first and then all its up-steps. For $h\in\{0,1\}$ put

$$L=h-q,\qquad U=b+h+q.$$

**Lemma.** $S^*$ minimizes the number of visits to the open interval $(L,U)$, counting times $0,\ldots,N-1$.

**Proof.** Count the terminal time $N$ as well, since its contribution is common to every walk. If $L\ge0$, the sorted walk visits each integer of $(L,U)\cap[0,b]$ exactly once and visits no other integer in the band. Every walk from $0$ to $b$ visits each of those levels.

Suppose $L<0$. Then $U>b$ and $U-b=q+h\ge q-h=-L$. If $u<-L$, every walk stays strictly between $L$ and $U$, since its range is contained in $[-u,b+u]$. Otherwise $S^*$ reaches $L$. Its descent visits the levels $L+1,\ldots,0$ in the band, and its ascent visits $L+1,\ldots,b$, giving $b+2(-L)$ band visits. Any walk reaching $L$ must visit both lists, the first before hitting $L$ and the second afterwards. Any walk reaching $U$ must likewise visit $0,\ldots,U-1$ before reaching it and $b,\ldots,U-1$ afterwards. That gives at least $b+2(U-b)\ge b+2(-L)$ visits. A walk reaching neither boundary stays in the band for all $N+1=b+2u+1$ times. This proves the lemma. ∎

## Remove and restore one neighboring zero and one

Count the qualifying unordered pairs at fixed integers $b\ge0$ and $q$ with $b+2q>0$. This pair-count statement makes sense for every weight, even if the corresponding radius becomes negative. Induct on the number of ones. If there is at most one one, every center is a rotation of the sorted center.

Otherwise delete any circular occurrence of $01$. Read the remaining walk starting immediately after the deleted pair. Its length is $N=n-2$ and its boundary heights are $S_0,\ldots,S_{N-1}$, with $S_N=b$. To reconstruct the larger word, insert a $+1,-1$ pair immediately before $S_0$. Label the boundary before the $+1$ step $A$, and the boundary between the two steps $C$. The old boundary $S_0$ follows the $-1$ step.

* Any pair of old boundaries retains its score, because a full traversal of the inserted pair has signed sum zero.
* The single pair $A,C$ has forward increment $+1$, independent of the center.
* From $A$ to the old boundary $j$ the forward increment is $S_j$. From $C$ to it the increment is $S_j-1$. These are exactly the remaining $2N$ pairs, including the two ending at $j=0$.

For each $h=0,1$, an increment $S_j-h$ fails the pair test precisely when $L<S_j<U$. By the lemma, the sorted smaller walk maximizes the number of qualifying new-to-old pairs for each $h$. By induction it also maximizes the old-pair count. Finally, inserting $01$ before the smaller word $1^u0^{u+b}$ gives $01\,1^u0^{u+b}$, a rotation of the sorted larger word. Thus the same sorted word attains both bounds at once. Adding the constant candidates gives the theorem. ∎

The Lean proof follows the insertion argument. The occupation bound is formalized via the distance traveled by a clipped walk. [Machine-checked theorem](../WangSorting/Theorem.lean) · [Independent word counter](../checks/check_all_weights.py)
