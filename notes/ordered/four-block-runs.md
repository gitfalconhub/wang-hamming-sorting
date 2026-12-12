# Four blocks of extra sites

[Theorem and case split](README.md) · [Counting formula](ledger.md) · [Padding proof](padding.md)

Use the notation and assumptions of [the many-run proof](many-long-runs.md), replacing the five-alternation hypothesis by the following one. After doubling a singleton, remove one representative per core run. The remaining $N=E+1$ sites read from left to right form **exactly four** nonempty constant blocks, of colors 0101 or 1010. The colors of separated longer runs can coincide, so their number is unbounded. At $d=p+E-1$ and every proper positive padding,

$$
G(B'0^M)-G(B0^M)\ \ge\ 5N-12\ \ge\ 8 .
$$

The proof uses the [counting formula](ledger.md) and [padding argument](padding.md). [Lean](../../WangSorting/Ordered/ExtraBlockBudget.lean) checks the final inequalities under the counting estimates proved here.

## Locations of the cuts

By reversing the core assume that the extra word has order $0^+1^+0^+1^+$. This leaves the counts unchanged by reversal of the full word followed by rotation, since a binary word passes an even cutoff on linear changes exactly when it passes the same cutoff on circular changes. As before $M=N-1+m$, and it suffices to prove the margin at $0\le m\le3$. Both weights are at most $d$ and a prefix with at most two changes cannot mismatch all extras. Hence $A'\le d+2$. Three changes now allow distance $d+3$.

Number one-runs $1,\ldots,p$ and zero-runs $1,\ldots,p-1$, with zero-run $j$ following one-run $j$. Denote the first and last run indices carrying extras in the first three blocks by $[f,u]$, $[h,t]$, $[v,w]$ respectively. Let $k$ be the first such index in the last block. Thus

$$
1\le f\le u<h\le t\le v\le w<k\le p .
$$

Define $a=h-u$, $b=v-t+1$, $c=k-w$. All three are positive and $a+b+c\le k-u+1\le p+1-f\le p$.

Any three-change candidate at $d+3$ mismatches all extras, so it must start in one and end in zero. It is optimal and every cut has mismatches on both sides. Its first ones interval ends at zero-run $j$, and its second ones interval starts and ends at zero-runs $s,z$, taking the whole terminal zero-runs. The possible indices are exactly

$$
u\le j<h,\qquad t\le s\le v,\qquad w\le z<k.
$$

Indeed these conditions say the first interval covers the first block of extra zeros, both intervals exclude all extra ones, and the second interval covers the second block of extra zeros. Conversely these choices give $p+1$ mismatches on the representatives and $N$ on the extras. Thus $Z=abc$ candidates attain $d+3$.

## The three-change row

Across both orientations there are at most $2\binom p3$ candidates with every cut flanked by mismatches, by the same three-index description as in the many-run proof. Exactly $Z$ of them reach $d+3$. A candidate at $d+2$ with an agreeing site beside any cut can improve by flipping that site. This gives a candidate at $d+3$ with at most three changes. It must still have three, since fewer cannot mismatch all four alternating blocks. Thus all such candidates at $d+2$ are obtained by moving a single cut of a maximizing candidate one site.

For fixed second and third cuts, the $a$ first cut positions are two sites apart. Indeed, between successive choices the intervening one and zero are singleton runs by the definitions of $u,h$. Their one-site moves therefore have at most $a+1$ distinct positions in total. The same argument applies to the $b$ choices of the second cut, with intervening singleton zero and one, and the $c$ choices of the third cut. Invalid moves and overlaps between the three sets can only lower the count. Thus the number at $d+2$ without full mismatch alignment is at most

$$
(a+1)bc+a(b+1)c+ab(c+1)=3Z+ab+ac+bc.
$$

The [ledger](ledger.md) charges one for distance $d+2$ and at most two for distance $d+3$, allowing us to discard the old refund. Hence the net three-change cost is at most

$$
2\binom p3+4Z+ab+ac+bc\le2\binom p3+4p^3/27+p^2/3.
$$

## The two-change row

Let $U,V$ count zero-ended internal windows at distances $d+2,d+1$ in the new core, $Q=U+V$, and $W$ the aligned windows among $V$. As in the many-run proof, $U$ is aligned and misses exactly one extra, meaning that it agrees at that site. The missed extra must belong to the first three blocks, since an interval cannot include both extra zero blocks while excluding the middle one block. Missing an extra from the first block requires the window to start between $t$ and $v$ and end between $w$ and $k-1$. Missing one in the second block requires starting at or before $f$ and ending between $w$ and $k-1$. Missing one in the third block requires starting at or before $f$ and ending between $u$ and $h-1$. These are necessary constraints, so

$$
U\le bc+f(c+a)\le (b+f)(a+c)-1\le (p+1)^2/4-1 .
$$

The aligned counts, the straightening of the remaining $V$, and the refund for windows agreeing at the mark use only $A'\le d+2$ and at least two extras of each color. They therefore still give

$$
Q\le4U+W+3,\qquad
C\le MQ+2U-b_m U_i,\qquad b_m=2[m\ge1]+M[m\ge2].
$$

Here $C$ is the net two-change cost and $U_i$ counts optima in $U$ agreeing on the inserted site. If $U=0$, all counted windows are aligned and the same inequalities hold. Let $S_x$ count aligned windows mismatching extra $x$ and $\Delta$ the number of 101 triples using the inserted extra. Of the $N$ extras each window in $U$ mismatches $N-1$, and each in $W$ mismatches $N-2$. Keeping the full latter contribution yields

$$
NQ\le4\sum_x S_x+4U+(8-3N)W+3N .
$$

The bound $Q\le4\Delta+4U_i+W-5$ is unchanged. With $q=\lfloor p^2/4\rfloor$ we have $U_i\le q$. This time $N\ge4$, so $(4m-b_m)U_i-5m$ is bounded at the four widths respectively by $0,2q-5,q-10,4q-15$. Put $L=\max(0,2q-5,4q-15)$. Then

$$
\begin{aligned}
C&\le NQ-Q+2U+4m\Delta+3W+L\\
 &\le4\sum_x S_x+5U+(10-3N)W+3N+4m\Delta+L\\
 &\le4\sum_x S_x+5U+3N+4m\Delta+L.
\end{aligned}
$$

## Paying both rows

Choose one extra at each of $u,h,v,k$. Their four opposite-color pairs form $u,u,p-v,v$ distinct triples respectively with a representative one on the opposite side of the zero. The two selected ones also give $k-h$ triples with intervening representative zeros. Every other extra gives at least two further triples with one selected extra of opposite color and a representative one. All these triples have exactly two extras. The three selected extras at $h,v,k$ give another triple using three extras. Thus the new triple count satisfies

$$
T'\ge \binom{p+1}3 +\sum_x S_x + 2u+p+k-h+2(N-4)+1
\ge \binom{p+1}3 +\sum_x S_x +p+4+2(N-4).
$$

As in the many-run proof the four-change slab can only grow, the old one-change fee vanishes, and there is no grouped endpoint cost. Subtracting both row bounds from $4T'+4m\Delta$ leaves at least $5(N-4)$ plus

$$
2\binom p3+4\binom p2+4p+4-5U-4Z-(ab+ac+bc)-L .
$$

At $p=3,4$ the respective upper bounds on $(U,Z,ab+ac+bc,L)$ are $(3,1,3,0)$ and $(5,2,5,3)$, giving at least $8,11$. For $p\ge5$ use $L\le p^2-15$ and the displayed bounds for $U,Z,ab+ac+bc$. The resulting lower estimate is

$$
P(p)=5p^3/27-19p^2/12+p/6+91/4 .
$$

At five it is greater than seven and the sought quantity is integral. At six it is $27/4$, but $U\le11$ instead of $45/4$ improves it by $5/4$. At seven it exceeds eight and it is increasing thereafter, since $P'(p)=p(10p-57)/18+1/6>0$ for $p\ge6$. This proves the stated margin at all four widths, hence at every proper padding.
