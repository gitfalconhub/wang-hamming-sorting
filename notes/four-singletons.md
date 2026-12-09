# At most three minority bits at cutoff four, for every proper radius

**Theorem.** For any binary center of length $n$ in which either bit occurs at most three times, sorting the center weakly increases the number of words of at most four linear changes within Hamming distance $d$, for every integer $0\le d<n/2$. The three minority bits can occupy arbitrary positions and the length is unbounded.

The only six-run case consists of three isolated ones with positive zero gaps $a,b,c$ and $n=a+b+c+3$, up to exchanging the two symbols. We treat this case first, and give the four-run reduction at the end.

## Trace identity

Put $s=1+y$ and write $t$ for changes and $y$ for mismatches. For a zero or one in the center, respectively, use
$$M=\begin{pmatrix}1&ty\\t&y\end{pmatrix},\qquad N=\begin{pmatrix}y&t\\ty&1\end{pmatrix}.$$
The trace of the ordered product counts indexed candidate words by circular changes and Hamming distance. Closing the word rounds linear changes up to an even number, so the circular and linear cutoff-four volume sums coincide.

Set $F_0=0,F_1=1,F_{m+2}=sF_{m+1}-y(1-t^2)F_m$ and $T_m=\operatorname{tr}(M^m)$. Let $D=t^2(1-t^2)(1-y)^2s^2$. The difference between sorted and original traces has the form $DH$ with
$$
2H=s\sum_{\rm cyc} T_a F_b F_c+
  [2t^2(1+y^2)-(1-y)^2]F_aF_bF_c.
$$

For a derivation set $K_X=2X-sI$ and write $X^m=(T_m I+F_m K_X)/2$ for $X=M,N$ by Cayley–Hamilton. Expand the sorted and unsorted traces using the same six run labels in the two cyclic orders. Each $K_X$ is traceless with scalar square, so all odd products have trace zero by cyclically cancelling a same-letter pair or taking the trace of one letter. Terms with zero or two $K$ factors cancel. For four $K$ factors the only nonzero differences occur when two $K_M$ and two $K_N$ remain in alternating cyclic order in the unsorted word. The omitted positions are one of the six adjacent pairs of positions on the alternating six-cycle. Their common trace difference is $\det[K_M,K_N]=16D$ by expanding the commutator $[A,B]=AB-BA$. Each of the three omitted zero runs is adjacent to two singleton one runs. With the overall $2^{-6}$ and the omitted singleton's trace $s$, the four-factor terms in $H$ give $(s/2)\sum T_aF_bF_c$.

For traceless $A,B$, Cayley–Hamilton gives $\operatorname{tr}(A^3B^3-(AB)^3)=\det[A,B]\operatorname{tr}(AB)$. Indeed writing $p=\det A,q=\det B,r=\operatorname{tr}(AB)$, the left side is $pqr-(r^3-3pqr)$ and $\det[A,B]=4pq-r^2$. Applying this to $A=K_M,B=K_N$ with $\operatorname{tr}(AB)=4t^2(1+y^2)-2(1-y)^2$ gives the remaining term in $H$.

## Taking the cutoff-four coefficient

For polynomials in $y$ let $U_j=1+y+\cdots+y^{j-1}$ for $j\ge1$, with $U_0=0$, and put $E_j=\sum_{r=0}^{j-1}r(j-1-r)y^r$. The recurrence for $F$ gives $[t^0]F_j=U_j$ and $[t^2]F_j=E_j$. For instance $\sum_{j\ge1}F_j v^{j-1}=((1-v)(1-yv)-yt^2v^2)^{-1}$ gives both by expansion. Also $[t^0]T_j=1+y^j$ and $[t^2]T_j=j y U_{j-1}$: a word of exactly two circular changes consists of a nonempty proper interval of ones with $j$ possible starting positions.

Writing $H_1=[t^2]H$, direct substitution gives
$$
\begin{aligned}
2H_1={}&s\sum_{\rm cyc} a y U_{a-1}U_bU_c+
        2(1+y^2)U_aU_bU_c\\
 &+ \sum_{\rm cyc} E_a[2sU_{b+c}-1-y^{b+c}+y^b+y^c].
\end{aligned}
$$
Here $(1+y^b)U_c+U_b(1+y^c)=2U_{b+c}$. The cutoff-four ball-volume gain at radius $d$ is $[y^d](1-y)s^2H_1$, after summing the trace difference over changes and distances. It suffices to show that $s^2H_1$ is symmetric and unimodal about $(n-2)/2$.

The factors $s$, all $U_j$ and all $E_j$ are symmetric unimodal with nonnegative coefficients, allowing zeros at both ends. The same holds for $s^2(1+y^2)$, whose coefficients are $1,2,2,2,1$, and for $2sU_{b+c}-1-y^{b+c}$ with coefficients $1,4,\ldots,4,1$. Products of symmetric unimodal sequences preserve this property: decompose each factor into nonnegative combinations of centered uniform intervals and convolve the intervals.

Group the two potentially separated bumps in the cyclic $a$-term with its first term:
$$
P_{a;b,c}=a s y U_{a-1}U_bU_c+E_a(y^b+y^c).
$$
Both summands are symmetric about $D/2$, where $D=a+b+c-1$. Assume $b\le c$ by symmetry. When $a=1$ the polynomial vanishes. For $a\ge2$ write $g(r)=r(a-1-r)$ for $0\le r\le a-1$ and zero elsewhere; thus the coefficients of the second summand are $g(j-b)+g(j-c)$. We prove that $P$ has nonnegative first difference at every $j\le\lfloor D/2\rfloor$.

* If $j\le c$, the late bump $g(j-c)$ has zero first difference. The early bump can decrease only for $1\le j-b\le a-1$, where its first difference $a-2(j-b)$ is at least $-a$. On this range $1\le j\le a+b-1$. The first difference of the first summand is
$$a[y^{j-1}]sU_{a-1}U_b(1-y^c)=a[y^{j-1}]sU_{a-1}U_b.$$
The latter product has positive integer coefficients on its complete support $0,\ldots,a+b-2$, so the difference is at least $a$ throughout the range where the early bump might decrease. At the other indices both first differences are nonnegative.
* If $c<j\le\lfloor D/2\rfloor$, then $1\le j-c\le j-b\le a-1$ by $2j\le a+b+c-1$. The first differences of the bumps sum to $2a+2b+2c-4j\ge0$. The first summand is already symmetric unimodal and has the same center.

Thus $P_{a;b,c}$ is nonnegative, symmetric and unimodal for all positive $a,b,c$. Multiply by $s^2$ and add the other factors already considered. Every resulting summand has center $(a+b+c+1)/2=(n-2)/2$. The first difference is nonnegative at every integer $d<n/2$, including the possible upper central tie. This proves the six-run case.

## Centers with fewer runs

For four circular runs $M^A N^B M^C N^L$ with positive lengths, the difference of the sorted and original traces is $D F_A F_B F_C F_L$. Indeed the sorted trace can be written as $\operatorname{tr}(M^A M^C N^B N^L)$, so the difference is $\operatorname{tr}(M^A[M^C,N^B]N^L)$. Cayley–Hamilton gives $X^j=F_jX-y(1-t^2)F_{j-1}I$ for $j\ge1$. The inner commutator is therefore $F_CF_B[M,N]$. By cyclicity, every term with a scalar in either outer factor has zero trace. The term with both nonscalar factors uses $\operatorname{tr}(M[M,N]N)=\operatorname{tr}(M^2N^2-MNMN)=\det[M,N]=D$.

Consequently the Hamming ball-volume gain is the first difference of $s^2\sum_i E_i\prod_{j\ne i}U_j$, where $i,j$ index the four runs and the subscripts denote their lengths. Every summand is symmetric unimodal about $(n-2)/2$, which gives the required inequality at all proper radii. A four-run comparison at every even cutoff has also been recorded on [Wang’s public research board](https://lefttosolve.com/api/desk/board?problem=mo-491521&since=899944).

A center with zero or two circular changes is already sorted up to rotation. If either symbol occurs at most three times, there can be at most six nonempty circular runs. Complementing both the center and candidates preserves distances and changes; the two sorted block orders differ only by rotation. This finishes all placements, including the empty and constant cases whenever a proper radius exists.

[Direct word-count verification](../checks/four_singletons.py)
