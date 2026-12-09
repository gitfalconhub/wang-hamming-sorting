# Short-run slopes of the cutoff-four sorting gap

Write $D_k(Y,d)$ for the sorted-minus-original ball volume at cutoff $k$, using zero for negative radii. In this note the sorted comparator is $1^w0^{n-w}$. At every even cutoff it can be cyclically rotated.

## Exact recurrence down to one inserted bit

Let $Y_L$ be a fixed circular pattern with a designated run of color $c$ and length $L$. At $L=0$ erase that run and join its neighbors. If the run was flanked by opposite bits, these neighbors have the same color. Write
$$S_L(d)=D_4(Y_{L+1},d)-D_4(Y_L,d).$$
The transfer matrices $X$ of either bit obey $X^2=(1+q)X-q(1-t^2)I$, with $q$ marking a mismatch and $t$ a change. Thus for $L\ge1$,
$$X^{L+1}-X^L=q(X^L-X^{L-1})+qt^2 X^{L-1}.$$
The same recursion applies to the sorted trace, because a unit extension of a fixed bit lengthens its one sorted run. It remains valid when several original runs collapse to that single sorted run. Taking the difference of the traces and extracting ball-volume coefficients gives
$$\boxed{S_L(d)=S_{L-1}(d-1)+D_2(Y_{L-1},d-1).}$$
We use nonempty residual words throughout; constant-center cases and centers with at most two circular changes already have gap zero. For a designated run in a center with at least four changes the residual word at $L=0$ is always nonempty.

All lower-cutoff terms encountered upon iterating this identity are nonnegative from a proper starting radius, by the [cutoff-two sorting proof](../WangSorting/Theorem.lean). The radius decreases one unit per deletion while the length decreases by one. In particular **every extension of a run in a four-run center has nonnegative slope**: the $L=0$ volume gap vanishes at the resulting two-run center, and the $L=1$ gap is nonnegative by the [four-run proof](four-singletons.md).

## The first step below the long-run bound

For a non-sorted center with $m\ge4$ circular runs, the slope extending a selected run of length $L=d\ge1$ is
$$
S_d(d)=\sum_{j=0}^{d-1}D_2(Y_d,j)+
\begin{cases}
-d & m=4,\\
1 & m=6,\\
0 & m\ge8.
\end{cases}
$$
To see the endpoint correction, let $\lambda=1\bmod q$ be the root of $(\lambda-1)(\lambda-q)=qt^2$ and let $\mu=q(1-t^2)/\lambda$. The error in replacing $X^{d+1}$ by $\lambda X^d$ is exactly $\mu^d(X-\lambda I)$. The selected color occurs in at least one other run, so the sorted color block has length at least $d+1$ and contributes no error through degree $d$ in $q$. In the original trace only the leading error matters. At $q=0$ the candidate must equal the center; retaining one copy of the selected bit produces $m$ changes, whereas removing the run entirely produces $m-2$. Subtraction therefore adds $q^dt^{m-2}(1-t^2)^{d+1}$ to the sorted-minus-original trace. Summing degrees through four in $t$ gives the three displayed values. The root term contributes the displayed sum of lower-cutoff gaps.

For $m=4$, the four-run trace formula gives
$$\sum_{j=0}^{d-1}D_2(Y_d,j)=[q^{d-1}](1+q)^2\prod_{i=1}^4 U_{L_i}(q),\qquad U_v(q)=1+\dots+q^{v-1}.$$
The chosen factor is $U_d$. The other factors with $(1+q)^2$ have positive integer coefficients throughout their support and degree $n-d-1$. For $n\ge2d$ this includes degrees $0,\dots,d-1$, proving the sum is at least $d$. Thus this first extension is monotone in the proper range in every case.

Base run lengths for a fixed-radius finite test may consequently be capped at $d$ when $d\ge1$. If the capped base length is below $2d+1$, take an intermediate radius-appropriate length exactly $2d+1$. The complement pairs of admissible candidates give equal volumes at every center at that length. From then on every unit extension covered here or by the long-run formula is nonnegative.

## Exact singleton-insertion formula

Let $B$ be a nonempty rooted word, and define $H_c(B,d)$ as the number of candidate words whose two endpoints both equal $1-c$, with exactly four linear changes and Hamming distance exactly $d$ from $B$. Then
$$V_4(cB,d)-V_4(B,d)=V_3(B,d-1)-H_c(B,d).$$
For a candidate on $B$, placing $c$ at the new position incurs no Hamming penalty. Its possible exclusion from the old circular cutoff consists precisely of words with endpoints $1-c$ and four linear changes. Placing $1-c$ at the new position adds one mismatch. The allowed shorter candidates then comprise every word of at most three linear changes and those four-change words whose endpoints both equal $1-c$. Subtracting the two cumulative counts of the exceptional four-change words leaves precisely the shell at $d$.

Choose $B^*$ to be the sorted center rooted at a change of color, so that $cB^*$ is cyclically sorted. Then
$$S_0(d)=D_3(B,d-1)+H_c(B,d)-H_c(B^*,d).$$
Even when $B$ begins and ends in $1-c$ the two shell counts alone can be in the unfavorable order. At $c=1$, $B=01010$, $B^*=11000$ and $d=2$ the shell counts are $0$ and $1$. Here $D_3(B,1)=1$, and the slope is zero. The sign of the full singleton-insertion expression at arbitrary radii and lengths remains open. Positive slopes for *all* insertions would imply full cutoff-four sorting by successively deleting bits down to the length-$2d+1$ equality case.

## A smaller finite core

Consider a maximal designated run with the same opposite color on its two outer sides. The word $B=Y_0$ read from that gap begins and ends in $1-c$. For proper radii $s=0,1,2$ the singleton slope $S_0(s)$ is nonnegative, as follows.

* At $s=0$ the sorted center is always admitted; inserting $c$ at the gap increases the number of circular changes by two (including when $B$ is constant in color $1-c$). Thus an originally excluded tested word cannot newly qualify.
* At $s=1$ every sorted center and every neighbor within distance one has at most four changes, so its ball volume grows by one when its length grows by one. The anchored insertion identity bounds the ordinary volume growth by $V_3(B,0)\le1$.
* At $s=2$ assume $n=|B|\ge5$, the proper-radius condition. If $B$ has at most two circular changes, its gap vanishes, and $cB$ has at most four changes. Its gap is nonnegative by the four-run theorem. Otherwise both colors occur at least twice. Write their counts as $w,z$; at this radius the sorted volume is $6n-15$ when both counts are at least three, and $6n-14$ when the smaller count is two, as follows from the [exact sorted count](four-radius-two.md). Sorted insertion therefore increases the volume by at least five. Because $B$ has equal endpoints, its linear and circular change counts agree. If $B$ has at least six changes, no single flip can get it below four changes, so $V_3(B,1)=0$. If $B$ has exactly four changes, an internal flip can enter cutoff three only at an isolated bit; at most three circular runs lie away from the one containing the seam. At most two further flips occur at the two word endpoints. The unchanged word does not qualify. Thus $V_3(B,1)\le5$. In both cases the anchored identity bounds the ordinary increment by the sorted increment.

For a proper old length $n>2d$, iterating the short-run recurrence preserves proper radii until it reaches radius zero or the singleton slope; negative radii give zero. The cutoff-two contributions are nonnegative, so **extending any maximal run of length $L\ge d-2$ weakly increases the cutoff-four sorting gap**. No claim of monotonicity at unrestricted short runs is used.

Consequently at each fixed $d\ge1$ it suffices to test nonconstant centers with at most $4+2d$ circular runs, each of length at most $\max(1,d-2)$, and with proper total length. Any center with more runs has zero ordinary volume. Otherwise cap its runs at the indicated bound. If the capped length is already proper, reextend one bit at a time using the theorem. If the cap takes it below $2d+1$, start the reextension proof at any intermediate length $2d+1$; complement pairing gives zero gap there for every center. Constant centers need no test. For $d=0$ the sorted center is admitted and the comparison holds immediately.

[Direct word-count verification](../checks/short_run_audit.py) · [Exhaustive deletion check through length 23](../checks/deletion_descent.cpp). The latter found nonnegative slopes for all 47,421,216 run deletions in 4,307,971 tested center/radius representatives with proper predecessor length. The unrestricted deletion sign is experimental.
