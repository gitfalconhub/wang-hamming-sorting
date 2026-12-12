# Counting the change in the grouping gap

[Theorem and case split](README.md) · [Padding proof](padding.md)

Throughout, $B$ starts and ends in one, $p\ge3$ counts its one-runs, $E=|B|-(2p-1)$ and $d=p+E-1$. We double one singleton run to obtain $B'$ and append $M=E+m\ge1$ zeros to each core, $m\ge0$. Put $N=E+1$. The old length is $n=2d+1+m$. The new length is $n+1$. Write $I=[m\ge1]$, $J=[m\ge2]$, where brackets denote indicators.

## From full words to core candidates

A candidate prefix has the same length as the core. Its rank is its number of linear changes. Its score is its Hamming distance from the core. A cut is a position between two successive unequal candidate bits.

Select one representative in each run of the doubled core, taking the original bit in the marked pair. Call the other sites extras, including the inserted bit $i$. Their number is $N$ after doubling and $E$ before. The $2p-1$ representatives alternate. A candidate restricted to them has at most its original rank. On each constant piece the number of mismatches exceeds the number of agreements by at most one. Since the total length is odd, the maximum numbers of mismatches on representatives at ranks at most $4,3,2,1$ are bounded by $p+2,p+1,p+1,p$, respectively.

Adding the extras gives the following bounds.

| Rank | Old score at most | New score at most |
|---|---|---|
| Four | $d+3$ | $d+4$ |
| Three or two | $d+2$ | $d+3$ |
| One or zero | $d+1$ | $d+2$ |

For rank two with endpoints 11, the candidate has a single interval of zeros. It can gain at most one mismatch on representatives over the constant-one candidate's $p-1$. Its doubled score is therefore at most $d+2$.

For a core $C$ of weight $w$ with $z$ zeros, set $\ell=|C|+M$. Let $T(C)$ count triples of increasing indices spelling 101. The [ordinary gap identity](../../WangSorting/SecondBoundary/OrdinaryGap.lean) gives

$$
G(C0^M,d)=4(\ell-2d-1)T(C)+
\sum_{d<h<\ell-d}\bigl(L(C,M,h)-L(1^w,M+z,h)\bigr).
$$

Here $L$ denotes the sum of lower endpoint corrections over all candidate prefixes, **half** the Lean quantity called `lowerSum`. The [shell partition](../../WangSorting/SecondBoundary/ShellCorrections.lean) pairs the upper and lower endpoint terms by complementation. This gives one copy of each undoubled lower correction, including at the central shell when $\ell$ is even. To use the shorter grouped prefix $1^w$, observe that its full word is unchanged. The polynomial contributions coincide at every height by the `grouped_short` identity. The partition then gives equality of the sums of the remaining corrections.

At a shell $h$, a candidate with score $a$ requires $q=h-a$ ones in the suffix. Its lower correction is zero if $q>0$. For $q\le0$ subtract the continuation of the [mixed-weight polynomial](../../WangSorting/SecondBoundary/LowRows.lean) from the actual count. The latter is zero when $q<0$. At $q=0$ the all-zero suffix is the only possibility, and counts if the word passes the cutoff. Substitution gives the following contributions in the indicated score ranges.

| Prefix | $q=0$ | $q=-1$ | $q=-2$ |
|---|---|---|---|
| Constant zero | $\binom M2$ | $M(M+2)$ | unreachable |
| Constant one | $0$ | $0$ | unreachable |
| One change, either orientation | $0$ | $M$ | unreachable |
| Two changes, endpoints 00 | $-M$ | $-(M+2)$ | $-(M+3)$ |
| Two changes, endpoints 11 | $0$ | $0$ | unreachable |
| Three changes, either orientation | $0$ | $-1$ | $-1$ |
| Four changes, endpoints 00 | $1$ | $0$ | $0$ |
| Four changes, endpoints 11 | $0$ | $0$ | $0$ |

The only possible still lower argument is $q=-3$ at rank four, with zero contribution. Higher ranks give zero. There are $m$ old shell heights and $m+1$ new ones. This distinction matters already at $m=0$, when the new height $d+1$ is present and the old range is empty.

## The grouped correction

Let $K$ be the cost from the grouped lower correction less the constant-zero row of the actual core. For one shell put $S=M+z$ and $v=w-h$. A grouped candidate with $t$ ones needs $t-v$ ones in its suffix, so only $t\le v$ matters. When $v<0$ the cost vanishes. At $v=0$ only the zero candidate contributes, giving

$$
K_0=\binom S2-\binom M2=Mz+\binom z2.
$$

At $v=1$ the zero candidate contributes $S(S+2)$ on the grouped side. A single one at either endpoint has rank one and gives zero. Each of the $w-2$ internal singleton ones contributes $-S$. Thus

$$
K_1=S(S+2)-(w-2)S-M(M+2)
=M(2z+2-w)+z(z+4-w).
$$

No larger $v$ occurs. Let $L_0$ count the doubled extra zeros, so $w'=d+2-L_0$. Denote the total new cost less the total old cost by $K_{\rm net}$.

| Condition | $K_{\rm net}$ |
|---|---|
| $L_0\ge2$ | $0$ |
| $L_0=1$, one mark or $m=0$ | $Mp+\binom p2$ |
| $L_0=1$, zero mark and $m\ge1$ | $M+p-1$ |
| $L_0=0$ | $M(p-N)+(p-1)(3-N)$ |

Indeed at $L_0=1$ the new zero count is $p$. The old weight reaches $d+1$ only for a zero mark, when its zero count is $p-1$ and its first shell exists only for $I=1$. At $L_0=0$ the mark is one and both cores have $p-1$ zeros. The equal $I K_0$ terms cancel and $K_1$ remains at $w'=p+N$.

## Exact gain and refunds

Write $T=T(B)$, $T'=T(B')$ and $\Delta=T'-T$. The increase counts triples containing $i$. Let $X_j,Y_j$ count rank-two prefixes with endpoints 00 at score $d+j$ on the old and new cores respectively. These are the indicators of nonempty strictly internal intervals of ones, also called windows. Let $R_j,R'_j$ count all rank-three prefixes there. Write $D'$ for the new rank-one count at $d+2$. The old count there is zero. Finally $F,F'$ count rank-four prefixes with endpoints 00 in the respective middle slabs, meaning scores strictly between $d$ and the full length minus $d$.

The window cost $C$ and the rank-three cost $R$ are

$$
\begin{aligned}
C={}&M\bigl[Y_1+Y_2+Y_3+I(Y_2+Y_3-X_1-X_2)+J(Y_3-X_2)\bigr]\\
&+2Y_2+(3+2I)Y_3-2I X_2,\\
R={}&R'_2+(1+I)R'_3-I R_2 .
\end{aligned}
$$

For example, a new window of score $d+3$ costs $M+3$ at the first height, $M+2$ at the second if present and $M$ at the third if present. Subtracting the old gap from the new one gives the exact identity

$$
A(m)=4T'+4m\Delta+F'-F-R-C+MD'-K_{\rm net}.
$$

Each case below may combine some costs and credits before bounding them. In the 010-containing cases $Y_3=0$, $K_{\rm net}=0$ and the letter $U$ denotes $Y_2$. In the other cases $U$ denotes $Y_3$.

Copying the candidate bit at the mark preserves its endpoints and rank and raises its score by zero or one. In particular $F'\ge F$ since the upper edge of the slab also increases by one. A new rank-four candidate at score $d+1$ mismatching both copies contracts outside the old slab. A candidate splitting the copies is outside the image automatically.

For the windows, let $A_j$ be the part of $Y_j$ agreeing at both copies, and $P_j$ the part splitting them. Every nonsplit window contracts to a unique old one, even at a core endpoint. Conversely copying the old candidate bit recovers that window. Therefore

$$
X_j=Y_{j+1}-P_{j+1}-A_{j+1}+A_j.
$$

A score-$d+3$ window must mismatch every extra. Its cuts must have mismatches on both sides, since an agreeing site beside a cut could be flipped to improve the score without increasing the rank. Hence $P_3=A_3=0$. This gives

$$
Y_3+Y_2-X_2-X_1=P_2-A_1,\qquad Y_3-X_2=-A_2.
$$

In particular the same old score-$d+2$ window may pay once from $I(X_1+X_2)$ and again from $JX_2$. The separate fixed refund $2I X_2$ is also present. This accounts for the multiplicities in the case proofs.

## Formal scope

[ExtraBlockLedger](../../WangSorting/Ordered/ExtraBlockLedger.lean) proves the shell identity for positive weight at most $d$ with the stated variation and length bounds. Specifically, for core length $l$ it requires $l\le d+p+1$ and at least $2p-2$ linear changes, in addition to positive padding and a proper radius. It retains the possible positive correction at rank two with initial bit one in that more general setting.

[ExtraBlockGain](../../WangSorting/Ordered/ExtraBlockGain.lean) proves a lower bound in the original counts when the new weight is at most $d$ and the old length is at most $d+p$, with both cores satisfying the change bound. It discards the nonnegative slab increase, new positive rows and old rank-three refund. The cases needing the grouped exceptions or retained positive rows use the written calculation above.
