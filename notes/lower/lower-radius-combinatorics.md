# The three-change loss one radius lower

Let $B$ start and end in one with $p\ge3$ one-runs, $E=|B|-(2p-1)$, $d=p+E-2$. Duplicate one marked singleton run to form $B'$. Choose one representative site per run of $B'$, keeping the original marked site. The remaining sites, called extras, number $N=E+1$ and include the inserted site $i$. Write $m=|B|+M-2d-1\ge0$ for the old middle width with positive exterior zero padding $M$.

Assume the **doubled** extras contain 01010 as a subsequence. The proof below shows why this holds in particular when the old maximum mismatch against prefixes with at most four changes is $H\le d+3$. The mark may be one of the five. Let $R'_j$ and $R_j$ count prefixes with exactly three changes at distance $d+j$ from the doubled and original cores respectively. Then the net three-change loss in the [ordinary-count ledger](lower-radius.md) satisfies

$$
R'_2+(1+[m\ge1])R'_3-[m\ge1]R_2-([m\ge1]+[m\ge2])R_3
\le 2\binom p3+\frac{3(p+2)^3}{25}+\frac{3(p+2)^2}4-2 .
$$

This is a written counting proof. The polynomial estimates and refund arithmetic are verified in [Lean](../../WangSorting/Lower/LowerRadiusBudget.lean). The cut geometry is not formalized.

## When five extras can be selected

Number the one-runs $1,\ldots,p$, and the zero-runs $1,\ldots,p-1$ following the respective one-runs. Assume first that the old extra word avoids 01010. After consecutive equal letters are merged it has at most two zero blocks. Take an interval from the first nonunit zero-run of each block through its last nonunit zero-run, including both complete terminal runs. These intervals cover all extra zeros and exclude every extra one. In the case of two blocks their union has four changes and distance $p+2+E$ on the old core. Indeed a constant-zero candidate gives $p$ mismatches on the alternating representatives, and each such interval gains one.

With one block the indicator has two changes and distance $p+1+E$, and has at least one agreement because the complement of the core has at least four changes. Flipping one agreeing site gives the remaining mismatch using at most two more changes. With no zero block start with the zero candidate and flip any two of the at least two zero sites. Thus avoidance gives $H\ge p+2+E=d+4$. Its contrapositive supplies the required five old extras when $H\le d+3$. In particular $p\ge4$ and $N\ge6$.

Conversely, with 01010 present, attaining $p+2$ mismatches on the representatives requires five constant pieces with mismatch surplus one each. Both endpoint candidate bits must be zero, and there can be no other cuts. To mismatch all five extras would require 10101 between these zeros, which needs six changes. Thus $H\le d+3$ exactly when the old extras contain 01010. The doubled assumption also allows $H=d+4$, since insertion can create the pattern. In that case we use only $N\ge5$.

## Saturated scores and the old refund

Choose five such extras, one each from zero-run $f$, one-run $h$, zero-run $v$, one-run $k$ and zero-run $g$, in that order. Thus

$$
1\le f<h\le v<k\le g\le p-1 .
$$

On the alternating representatives, a prefix with at most three changes has at most $p+1$ mismatches. Each constant piece has at most one more mismatch than agreement and there are at most four pieces, with odd total length. The prefix must agree on at least one of the five selected extras, since their complement has four changes. Its doubled score is therefore at most $p+1+N-1=d+3$. Equality requires exactly one agreement on the five and a mismatch on every other extra.

A candidate of at most two changes cannot attain equality. For a single interval of ones with endpoints zero, its ones among the five selected sites form an interval. Against 01010 this gains at most one mismatch over the two obtained by 00000. Hence it agrees on at least two of the selected extras. A candidate with endpoints one and at most two changes scores at most $p$ on the representatives, since the constant-one candidate scores $p-1$ and an interval of zeros gains at most one. The at-most-one-change case also scores at most $p$ by the odd-length argument. This proves $A'\le d+2$ for the internal interval maximum. Every such interval reaching $d+2$ uses both agreements on the selected extras.

Every three-change prefix attaining $d+3$ has mismatches on both sides of every cut. An adjacent agreeing site could be flipped to improve the score without increasing the change count. Consequently every cut lies on a core run boundary, and the copies have the same candidate bit. Deleting one copy preserves the three changes and gives score $d+2$ or $d+3$ on the old core. Copying the candidate bit recovers the prefix. Thus $R'_3\le R_2+R_3$, leaving net loss at most $R'_2+R'_3$ at every width, including $m=0$.

## Three cut ranges

Call a candidate aligned when each of its cuts has mismatches on both sides. For a three-change aligned candidate starting in one, its first interval of ones abuts the left endpoint and ends at the end of zero-run $j$. Its second ones interval starts at the beginning of zero-run $r$ and ends at the end of zero-run $q$. These three indices satisfy $1\le j<r\le q\le p-1$. The description is injective and gives at most $\binom p3$ aligned candidates. Reversal gives the other orientation, for a total of at most $2\binom p3$, including all of $R'_3$.

Set

$$
A=h-f,\quad B_0=v-h+1,\quad C=k-v,\quad D=g-k+1,\quad F=f,\quad G=p-g.
$$

Use $B_0$ here solely as a width, to distinguish it from the old core $B$. All six widths are positive. At score $d+3$ the candidate on the five extras must be 10101 with precisely one letter changed to an agreement. For the orientation starting in one and ending in zero the following table lists necessary ranges, inclusive at both ends.

| Agrees on site | Five candidate bits | $j$ | $r$ | $q$ | Product of widths |
|---|---|---|---|---|---|
| First | 00101 | impossible | | | |
| Second | 11101 | $v,\ldots,k-1$ | $k,\ldots,g$ | $g,\ldots,p-1$ | $CDG$ |
| Third | 10001 | $f,\ldots,h-1$ | $k,\ldots,g$ | $g,\ldots,p-1$ | $ADG$ |
| Fourth | 10111 | $f,\ldots,h-1$ | $h,\ldots,v$ | $g,\ldots,p-1$ | $AB_0G$ |
| Fifth | 10100 | $f,\ldots,h-1$ | $h,\ldots,v$ | $v,\ldots,k-1$ | $AB_0C$ |

The first row would require five changes once the initial and terminal bits are included. In each other row all three changes are forced by those endpoints and the five prescribed bits. The listed cuts lie between successive groups having different candidate bits. Further extras can restrict these ranges. Reversal exchanges $A,D$, $B_0,C$, and $F,G$. The other products are $AB_0F,ADF,CDF,DB_0C$.

Write $x=A+D$, $y=B_0+C$, $z=F+G$. Then $S=x+y+z=p+2$. Summing the eight products gives

$$
Z=z(AB_0+AD+CD)+xB_0C .
$$

## Candidates one step from a cut

Any unaligned three-change candidate of score $d+2$ improves to $d+3$ by flipping an agreeing site adjoining a cut. A drop in change count is impossible by the two-change bound above. Therefore it arises by moving one cut of a saturated candidate by one site. This argument includes a cut adjoining the end of the core or an isolated candidate bit, since an improving move that deleted a change would contradict the same bound.

In a row with width product $abc$, fix the second and third cut indices. For the first index let $j_0$ and $j_1$ be the smallest and largest actually attained values, if there are any. Both extremal candidates agree on the same one of the five extras and mismatch all other extras. Thus between their first cut positions there are **no extra sites**. The two candidates assign opposite bits there, whereas all their bits on extras are prescribed identically. The intervening runs are therefore singletons, making the two cuts exactly $2(j_1-j_0)$ sites apart. Every attained position lies on that same step-two grid. The union of all one-site shifts is contained in a single step-two grid with $j_1-j_0+2\le a+1$ positions. This reasoning does not assume that every index or every triple in the box occurs.

The identical argument holds for either other cut after fixing the other two indices. The shifted candidates in the row therefore number at most

$$
(a+1)bc+a(b+1)c+ab(c+1)=3abc+ab+ac+bc .
$$

Summing over the eight rows bounds the unaligned contribution by $3Z+\Sigma$, where

$$
\Sigma=2(AB_0+AD+CD)+z(2x+y)+xy+2B_0C .
$$

Together with the aligned count and old refund, the net loss is at most $2\binom p3+3Z+\Sigma$.

## Uniform bounds on the sums

Let $u=B_0-C$ and $v_0=A-D$. Expanding the preceding expressions gives

$$
\begin{aligned}
4Z&=z(x+y)^2+(x-z)(y^2-u^2)-z(v_0-u)^2,\\
\Sigma&=S^2/2+x(S-x)-z^2/2-(v_0-u)^2/2.
\end{aligned}
$$

Thus $\Sigma\le3S^2/4-2$ since $z\ge2$. For $x\le z$, the first identity gives $4Z\le z(S-z)^2\le4S^3/27$. For $x\ge z$ it gives

$$
4Z\le x\big((S-x)^2+z(x-z)\big).
$$

If $x\ge2S/3$ then $z\le S-x\le x/2$, so $z(x-z)\le(S-x)(2x-S)$ and $4Z\le x^2(S-x)\le4S^3/27$. Otherwise $z(x-z)\le x^2/4$. For $r=x/S\le2/3$ use

$$
\frac4{25}-r\left((1-r)^2+\frac{r^2}4\right)
=\frac{(5r-2)^2(4-5r)}{100}\ge0 .
$$

This proves $Z\le S^3/25$ and completes the stated rank-three estimate.
