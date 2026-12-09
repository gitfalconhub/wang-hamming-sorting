# An alternating prefix at cutoff four

**Theorem.** For all integers $m,u,z\ge0$ with $u\le z$ and all proper Hamming radii $2d<2m+u+z$, the cutoff-four volume at $(01)^m1^u0^z$ is at most the volume at $1^{u+m}0^{z+m}$. The same holds after a cyclic rotation, reversal, or simultaneous exchange of both bits. The number of circular runs and both constant-block lengths can grow without bound. The cutoff-three comparison needed in the proof is established below.

Write $N=u+z$, $b=z-u$, $q=u-r$, $h=b+2q>0$ and $I(x)=[x\le-q\text{ or }x\ge b+q]$. Radius $r$ may be negative; define a negative-radius ball to be empty. At stage $m$ the radius is $r+m$. For a center $y$ let $S_0,\ldots,S_N$ be its prefix heights, counting zeros up and ones down. Put
$$
\begin{aligned}
F(y)&=\sum_{j<N}I(S_j)+\sum_{i<j<l<N}I(S_i-S_j+S_l),\\
G(y)&=\sum_{j\le N}I(H_j)+\sum_{i<j<l\le N}I(H_i-H_j+H_l),\qquad H_j=S_j-1.
\end{aligned}
$$
The drift and threshold are held fixed when adding $01$. The length in these formulas always refers to the word being evaluated.

Closing the last-to-first edge of an odd-cutoff candidate with the opposite sign makes the number of marked boundaries odd. A candidate and its complement thus correspond to one odd boundary set; cutoff three allows sizes one and three. For a singleton or triple of boundary indices the two Hamming distances to the center are $u+s$ and $z-s$, where $s$ can be chosen as $S_j$ or $S_i-S_j+S_l$; changing the chosen phase exchanges the two. At most one qualifies because $2r<N$. This proves $F(y)=V_3(y,r)$ for any word with $u$ ones and $z$ zeros. For cutoff four the [insertion identity](cutoff-four.md) at radius $r+1$ gives
$$V_4(01y,r+1)-V_4(y,r)=F(y)+G(y).$$
Indeed expanding the last index $N$ in $G$ uses $I(b-s)=I(s)$ and recovers exactly the shifted singletons, pairs, and triples of that identity. The zero-length case follows directly.

## The cutoff-three premise

For the all-zero center of length $n$, the number of weight-$j$ words of at most three changes is $2j(n-j)-n+2$ for $1\le j<n$. There are $n-j+1$ ways to choose one run of ones. With two runs of ones at least one endpoint must be one; there are $(j-1)(2(n-j)-1)$ choices. Thus for $0\le d<n$,
$$R(n,d)=V_3(0^n,d)=1+(n-1)d^2-\tfrac23d^3+\tfrac53d.$$
Antiperiodic rotation of a word moves any chosen prefix to the end, complementing that prefix in candidates and center. This preserves the number of antiperiodic change marks and the Hamming distance. In particular a sorted center has volume $R(n,d)$.

We shall use the single-exception comparison at cutoff three. For the center $0^a1\,0^c$ and the matrices $M,N,F_j,U_j,E_j$ of the [transfer proof](four-singletons.md), write $Q$ for the matrix swapping the two states. The difference of constant and tested transfer traces is
$$\operatorname{tr}(M^a(M-N)M^cQ)
=t(1-t^2)(1-y)^2(1+y)F_aF_c.$$
Here the swap records the antiperiodic closing edge. When either exponent is zero the two centers are antiperiodic rotations of each other. Expanding both powers by Cayley–Hamilton therefore leaves only their $F_aF_c$ product times the case $a=c=1$. For length three the two words excluded at cutoff one are $010,101$, while cutoff three includes all words. Their weights at the two centers give the displayed factor. The cutoff-three ball gain is consequently the first difference of $(1+y)(E_aU_c+U_aE_c)$, whose nonnegative coefficients are symmetric unimodal about $(a+c-1)/2=(n-2)/2$. This gives the desired comparison. The same argument treats endpoints directly.

Let $Y_j=(01)^j1^u0^z$ and let $B=(S_0,\ldots,S_{N-1})$ be the sorted base heights. The height list for $Y_j$ is $j$ consecutive copies of $(0,1)$ followed by $B$. Partitioning singleton and triple terms by the number of prefix blocks they meet gives
$$F(Y_j)=F(Y_0)+jL_1+\binom j2L_2+\binom j3L_3,$$
where
$$\begin{aligned}
L_1={}&I(0)+I(1)+\sum_{x\in B}I(x-1)
+\sum_{i<l<N}\{I(S_l-S_i)+I(1+S_l-S_i)\},\\
L_2={}&I(-1)+I(0)+I(1)+I(2)
+\sum_{x\in B}\{2I(x)+I(x-1)+I(x+1)\},\\
L_3={}&I(-1)+3I(0)+3I(1)+I(2).
\end{aligned}$$
The list sums count each occurrence of a height.

First assume $r\ge0$. The polynomial $R(N+2j,r+j)$ in the same binomial basis has coefficients $R(N,r)$, $2Nr+N+2$, $2N+4r+6$, and $8$. Its constant coefficient equals $F(Y_0)$. For the first coefficient, $Y_1=0\,1^{u+1}0^z$ is antiperiodically equivalent to $0^z1\,0^{u+1}$. The single-exception comparison proves $L_1\le 2Nr+N+2$. For the second coefficient, precisely $h-1$ entries of $B$ fail the test $I(x)=1$. Indeed $B$ is the concatenation of $0,-1,\ldots,1-u$ and $-u,\ldots,b-1$, with an empty first list if $u=0$. When $q\le0$ the $h-1$ interior heights all lie in $[1,b-1]$. When $1\le q\le u$, the two runs supply $q$ and $b+q-1$ interior heights respectively. Therefore
$$L_2\le 4+4N-2(h-1)=2N+4r+6.$$
Finally $L_3\le8$. Termwise comparison of the binomial coefficients proves $F(Y_j)\le R(N+2j,r+j)$.

For $r=-a<0$ there is nothing to show until $j\ge a$. If $a\ge3$, any word with at most three linear changes restricts on the initial $2j$ alternating bits to at most four constant segments. Each segment has match-minus-mismatch advantage at most one. Thus it incurs at least $j-2$ mismatches, more than $j-a$.

It remains to consider $a=1,2$. The indicator now cuts at $-u-a$ and $z+a$. For $N>0$, every base pair increment lies in $[-u,z-1]$, and every base height lies in $[-u,z-1]$, with the bottom $-u$ occurring exactly once. Hence the pair sum in $L_1$ vanishes; the only possible surviving base terms in $L_1,L_2$ are the single bottom term $I(x-1)$ when $a=1$. For $N=0$ the list is empty. When $a=1$ these observations give $L_1\le1$, $L_2\le3$, $L_3\le5$ (if $N=0$ the three shifts $-1,1,2$ can all qualify, but there is then no bottom term). For $a=2$ they give $L_1=0$ and $L_2,L_3\le1$. Translate the polynomial to the basis in $j-a$: its first three nonconstant coefficients become
$$L_1+aL_2+\binom a2 L_3,\qquad L_2+aL_3,\qquad L_3.$$
For $a=1$ they are at most $4,8,5$, and for $a=2$ at most $3,3,1$. The reference coefficients starting at radius zero are $N+2a+2$, $2(N+2a)+6$, and $8$. The tested constant coefficient is a radius-zero ball, of size at most one. This finishes the cutoff-three proof for every threshold.

## Auditing the two insertion inequalities

For $y^*=1^u0^z$, Antigravity's first assertion is
$$G(01y)-G(y)\le G(01y^*)-G(y^*).$$
The new shifted heights before $(H_0,\ldots,H_N)$ are $-1,0$. Separating their singleton/triple contributions gives
$$I(-1)+I(0)+\sum_{l=0}^N I(S_l-2)
+\sum_{0\le j<l\le N}\{I(S_l-S_j)+I(S_l-S_j-1)\}.$$
The first sum is maximized by the sorted walk. It counts visits outside $(2-q,b+2+q)$. If $2-q\ge0$, the sorted walk traverses each positive level up to $b$ exactly once; all walks must do so. If $L=2-q<0$, put $U=b+2+q>b$. A walk reaching $L$ has at least $b-2L$ visits inside the interval and one reaching $U$ has at least $2U-b>b-2L$; a walk staying within has $N+1$. For the lower endpoint, count one visit to each of $0,-1,\ldots,L+1$ before a hit of $L$, and one to each of $L+1,\ldots,b$ after it. For the upper endpoint use $0,\ldots,U-1$ before the hit and $U-1,\ldots,b$ afterward. The sorted walk attains the lower bound whenever $u\ge-L$, and otherwise no walk reaches a tail.

If $h=1$ then $I$ is identically one. If $h\ge2$, write $I_{B,Q}(s)=[s\le-Q\text{ or }s\ge B+Q]$. Then
$$I(s)+I(s-1)=I_{b+1,q}(s)+I_{b+1,q-1}(s).$$
The pair sums on the right are exactly the cutoff-two boundary counts on $y0$ at radii $u-q$ and $u-q+1$, after removing the word-independent constants. Both radii are proper; a negative radius contributes zero. The [cutoff-two sorting theorem](../WangSorting/Theorem.lean) bounds both by their values on the sorted $y^*0$.

For the second assertion set $w\ge1$, $z\ge w$, $b=z-w$, and $J(k)=I(k)+I(k-1)$. Compare $y^*=1^w0^z$ and $y'=0\,1^w0^{z-1}$. Their shifted heights have three successive pieces. The first is $-1$ in both. On $M=\{1,\dots,w\}$, the sorted heights are $-1-i$ and the other heights are larger by two. On the final piece the common heights are $-w+r$ for $0\le r<z$. Triples with two indices in $M$ cancel. The three indices in $M$ give the nonnegative sum
$$T=\sum_{i<j<l\in M}\{I(-1-i+j-l)-I(1-i+j-l)\};$$
the first argument is at most $-3$, and $I(s)\ge I(s+2)$ there since $b\ge0$ and $h>0$. Singletons give $J(-w)-J(0)$. The triples using an initial, middle and final index give $\sum_{r=0}^{z-1}(J(r)-J(r-w))$. Those using a middle and two final indices give $\sum_{k=1}^{z-1}(z-k)(J(k-w)-J(k))$. Adding gives
$$G(y^*)-G(y')=T+\sum_{k=1}^{z-2}(z-1-k)(J(k-w)-J(k)).$$

For a direct proof of the last sum's sign, if $h=1$ it vanishes. Otherwise $2-J$ is the sum of the two interval indicators for $(-q,b+q+1)$ and $(1-q,b+q)$, with integer arguments. Each interval $B$ is symmetric about $(z-w+1)/2$, hence $B(k-w)=B(z+1-k)$. On $1\le k\le z$ the weights $\max(0,z-1-k)$ decrease. For $k\le(z+1)/2$, the point $k$ is at least as close to the center of $B$ as its reflection $z+1-k$ is, so $B(k)\ge B(z+1-k)$. Pairing each $k$ with its reflection proves the sum is nonnegative, even when the band crosses an endpoint. This establishes $G(y')\le G(y^*)$.

## Iteration and the limit of rerooting

Inductively $G(Y_j)\le G(1^{u+j}0^{z+j})$ follows by applying the first insertion inequality with $y=Y_{j-1}$ and the second to its sorted comparator after insertion. The cutoff-three proof above gives the same comparison for $F$. In the cutoff-four insertion identity, the sorted comparator after one insertion is $0\,1^{u+j}0^{z+j-1}$, a cyclic rotation of the sorted word. Since cutoff four is even, the original linear volume is cyclically invariant. Summing the increments starting at the sorted $Y_0$ proves the theorem.

Ordinary rotations do not preserve $G$. In fact a choice of which $01$ to delete need not allow a second application of the first insertion inequality. With $P=(0011)^3$ and $q=1$, every cyclic rooting of $P$ at $01$ gives the same residual word $1001100110$. Its $G$ is $139$. Every rotation of that remainder starting with $01$ has $G\le133$. Even allowing reversal and bit exchange gives a maximum of $135<139$ over the $01$-initial representatives. Replacing the remainder by such a representative would reverse the bound needed for the induction. This rules out using rotation choice alone to extend this argument to arbitrary words.

[Independent original-word and coefficient checks](../checks/four_alternating.py)
