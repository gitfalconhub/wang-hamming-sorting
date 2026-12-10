# Four distinct changes with a bound on the shortest peers

Let $L=(1,L_1,\ldots,L_{m-1})$ be the alternating circular profile with marked bit 0 and $m=2p\ge 8$. Write $s_j$ for the sum of the $j$ shortest unmarked run lengths. If $d>p$ and $s_{p-2}\ge d-2$, then the [four-distinct-run slope](distinct-transition-reduction.md) is at least
$$
[q^d]\,\frac{q^2(1+q)^2}{(1-q)^4}
=\frac{(d-1)(2(d-1)^2+1)}{3}>0.
$$
It equals this quantity if $s_{p-3}\ge d$. The result directly controls the distinct-run term, including profiles whose unmarked lengths are all strictly below the radius. The previous shortest-run argument used the ordinary cutoff-four volume or the neutral slope with additional terms.

## Subset expansion

Write $H=1-q$, let $E_b$ project onto bit $b$, and take $X_b=D_{b,1}+tO_b$ as the one-letter transfer. Each $O_b$ has a mismatch factor $q$ exactly when its arrival bit differs from $b$. The pure transfer for an unmarked length $L$ satisfies
$$
 H A_{b,L}=T_b-q^L V_b,\qquad
 T_b=X_b-qI=H E_b+tO_b,\qquad
 V_b=X_b-I=-H E_{1-b}+tO_b.
$$
The mark contributes $qV_0$, because its pure increment is $A_{0,2}-A_{0,1}=q(X_0-I)$.

For a subset $S$ of the peers, choose $V_b$ at positions in $S$ and $T_b$ elsewhere. Denote the corresponding traces by $C_S^{\mathrm{sort}}$ and $C_S^{\mathrm{alt}}$. Put
$$
 R_S=(-1)^{|S|}[t^4](C_S^{\mathrm{sort}}-C_S^{\mathrm{alt}})/H^{m-4}.
$$
Each term of degree four has four off-diagonal factors and $m-4$ diagonal factors, so $R_S$ is a polynomial divisible by $q$. After dividing by $H$ for the cumulative radius count, the desired slope is
$$
 [q^d]\sum_S q^{\sum_{i\in S} L_i}\frac{R_S}{H^4}.
$$
Subsets of size at least $p-2$ cannot contribute when $s_{p-2}\ge d$.

## The alternating trace through degree four

At a diagonal site the bit is forced to equal its **effective bit**, which is the original bit except at the mark and at sites in $S$. At an off-diagonal site the incoming and outgoing bits differ, so one of the two is the effective bit. Choosing the effective bit at one of those endpoints realizes the effective color circle as a subsequence of a trajectory with four changes. Deleting a site from a circular sequence cannot increase its changes.

The set of flips is $K=\{0\}\cup S$. An edge of the original alternating circle remains changing exactly when the flip status at its two endpoints agrees. If $e(K)$ counts the edges with both endpoints in $K$, the effective circle therefore has $m-2|K|+2e(K)$ changes. At $|S|<p-3$ this is greater than four, so the alternating term vanishes. At $|S|=p-3$ it can contribute only when all flips are isolated. In that case it has exactly four effective runs. The first and last position in each effective run are unflipped, since a flipped position has the same effective bit as both neighbors. In particular, the mark belongs to an effective run of length at least three and lies in its interior.

Every trajectory contributing through four changes must use exactly one to separate each pair of successive effective runs. At a boundary the change can be at the last position of the previous effective run, which incurs a factor $q$, or at the first position of the next run, which incurs a factor 1. These are the only choices, because a change at position $i$ lies between the effective samples at $i-1,i$ or at $i,i+1$. A choice at each boundary gives a valid trajectory exactly when no singleton position is chosen by both its neighboring boundaries. The four choices then determine its phase as well.

Let $W_S(q)$ count these legal choices by number of changes assigned to the last position of their preceding run. All off-diagonal sites are unflipped, so after multiplication by $(-1)^{|S|}$ and division by $H^{m-4}$, the alternating term is $-qW_S(q)$, with the minus sign coming from the diagonal at the mark. Furthermore $[q^2]W_S(q)\ge1$. Assign the exit of the mark's effective run and the next boundary to their preceding positions, and both other boundaries to their following positions. There is no collision at either shifted boundary. The first follows a run of length at least three, and the second follows a boundary already assigned to a preceding position.

## The sorted trace through degree four

Over formal power series in $t$ with coefficients in $\mathbb Q(q)$, the two matrices $X_b$ share the eigenvalues $\lambda_+=1+q t^2/H+O(t^4)$ and $\lambda_-=q-q t^2/H+O(t^4)$. For the larger-root projectors $P_b$,
$$
 \operatorname{tr}(P_0 P_1)=\frac{t^2(1+q)^2}{(\lambda_+-\lambda_-)^2}.
$$
The smaller-root product has equal trace, and mixed-root products have constant coefficient 1. The overlap follows by substituting $P_b=(X_b-\lambda_-I)/(\lambda_+-\lambda_-)$ and using $\operatorname{tr}(X_0 X_1)=2q+t^2(1+q^2)$ and $\lambda_+\lambda_-=q(1-t^2)$.

The eigenvalues of $T_b$ begin in degrees 0 and 2 on the larger and smaller roots, respectively. For $V_b$ they begin in degrees 2 and 0. Let $e,o$ count selected peers of colors 0 and 1. The four contributions to the sorted trace have the following minimum degrees, with color 0 first.

| Roots | Minimum degree |
| --- | ---: |
| larger, larger | $4+2(e+o)$ |
| larger, smaller | $2+2e+2(p-o)$ |
| smaller, larger | $2(p-1-e)+2o$ |
| smaller, smaller | $2+2(p-1-e)+2(p-o)$ |

Thus for $|S|<p-3$ the only degree-four term is at $S=\varnothing$. There the larger-root eigenvalue of the mark starts with $q^2 t^2/H$, all other larger-root eigenvalues start with $H$, and the overlap starts with $t^2(1+q)^2/H^2$. Consequently $R_\varnothing=q^2(1+q)^2$.

At $|S|=p-3$, the sorted term can survive only on the smaller, larger branch when $o=0$. All selected sites then have color 0. The two unselected peers of color 0 each contribute $-q t^2/H$, the mark contributes $-qH$, the selected peers each contribute $-H$, the peers of color 1 each contribute $H$, and the mixed overlap contributes 1. After normalizing this yields $-q^3$. Such an $S$ cannot have adjacent flips, since both the mark and all selected peers have color 0.

In the first nonempty subset layer, $R_S$ is zero when the alternating trace vanishes. In the remaining cases it equals $qW_S(q)$ minus $q^3$ if $o=0$. It is coefficientwise nonnegative by the two-shift choice. All lower nonempty layers vanish. If $s_{p-2}\ge d$, all higher layers are excluded, which proves the lower bound for that case. When $s_{p-3}\ge d$, only the empty subset contributes and the bound is an equality.

## The next subset layer

Suppose $|S|=p-2$ and again let $K=\{0\}\cup S$. The degree estimate in the sorted table excludes every branch through degree four except possibly the smaller, larger branch when every site of $S$ has color 0. The effective circle has $2+2e(K)$ changes, so the alternating trace vanishes when $e(K)\ge2$. Those subsets have no sorted term either.

If there is exactly one adjacent flipped pair, the effective circle has four boundaries. Three of these are between two unflipped sites and one is between the two flipped sites. At the latter boundary either change incurs a minus sign, and the mismatch weight is reversed. The endpoint choice at each boundary still has total weight $1+q$. The two effective runs at the flipped boundary have length at least two, so any singleton runs lie among the other two consecutive runs. A collision at a singleton forces its incoming switch to be assigned to its first position and its outgoing switch to be assigned to its last position, of combined weight $q$ at two unflipped boundaries. Two neighboring singletons cannot have simultaneous collisions, as they would require distinct choices for their shared boundary. If $k$ counts singleton effective runs, the mark and the unique flipped boundary together give the sign and factor in
$$
 R_S=-q\big((1+q)^4-kq(1+q)^2\big),\qquad 0\le k\le2.
$$

Now suppose all flips are isolated. The effective circle has two runs, each of odd length with unflipped endpoints. A four-change trajectory must use one switch at each effective boundary. The two extra switches go between two consecutive effective samples of equal bit. At most two switches fit between successive effective samples, since only switches at their two incident sites can lie between them. Thus the extra pair is at consecutive sites within an effective run, with one flipped site and one unflipped site. Their combined mismatch weight is 1 if the flipped site comes first and $q^2$ if the unflipped site comes first. After absorbing the sign of $S$, the sign from the extra pair cancels the global minus from the mark, even if the pair contains the mark. There are $p-1$ possible extra pairs of each mismatch weight. Let $h\in\{1,2\}$ be the number of effective runs of length at least two. Among the extra pairs of weight 1, all permit a choice with both boundary switches at their following positions, as none uses the first position of a run. Choosing just one preceding position requires exiting a long run, and its last pair must then be excluded from the $p-1$ choices. Choosing two preceding positions excludes the last pair of each long run. Reversing the circle exchanges the first and last positions and gives the corresponding counts for pairs of weight $q^2$. The normalized alternating polynomial is
$$
 q\big((p-1)+h(p-2)q+2(p-1-h)q^2+h(p-2)q^3+(p-1)q^4\big).
$$

The surviving sorted branch requires all selected peers to have color 0. Then the unflipped position of color 0 is a singleton effective run and $h=1$. With $c=q/H$, the relevant eigenvalue expansions are
$$
 \lambda_-=q-ct^2+(c^2/H)t^4+O(t^6),\qquad
 \lambda_+=1+ct^2-(c^2/H)t^4+O(t^6).
$$
The unnormalized signed mixed-root expression is
$$
 (-1)^{p-2}q(\lambda_--1)^{p-1}(\lambda_--q)
 (\lambda_+-q)^p \big(1-\operatorname{tr}(P_0P_1)\big).
$$
Its $t^4$ coefficient divided by $H^{m-4}$ is $(2p-2)q^3-q^2(1+q)^2$, using the fourth-degree term of $\lambda_--q$ and the second-degree terms at the other factors. Subtracting the alternating term gives $R_S=-(p-1)(q+q^2+q^4+q^5)$. In all other isolated-flip cases the sorted trace is zero. At degrees one and two the magnitudes of the negative coefficients are therefore as follows.

| Configuration of $K$ | Degree one | Degree two |
| --- | ---: | ---: |
| isolated flips of color 0 | $p-1$ | $p-1$ |
| isolated flips of both colors | $p-1$ | $h(p-2)\le 2(p-2)$ |
| one adjacent flipped pair | $1$ | $4-k$ |

## Paying for the next subset layer

Assume $s_{p-2}\ge d-2$ and $d>p$. There cannot be $p-1$ unit peers, since that would give $s_{p-2}=p-2<d-2$. The $(p-1)$st shortest peer is therefore at least two and $s_{p-1}\ge d$. Subsets of cardinality $p-1$ or higher cannot contribute. A subset of cardinality $p-2$ has residual radius $r=d-\sum_{i\in S}L_i$, with any negative contribution at $r=1$ or $r=2$. Its loss comes from the available coefficient of $-R_S/H^4$. When $r=1$, the loss of an isolated-flip set is $p-1$, and the loss of a one-adjacency set is 1. When $r=2$, these losses are at most $5(p-1)$ for an isolated-flip set of one color, $6p-8$ for one of both colors, and $8-k$ for a one-adjacency set.

Allocate each loss to first-layer subsets formed by deleting one peer from $S$, with the mark always retained. For isolated flips any peer is deletable. At $r=1$ allot 1 to every deletion and the remaining 1 to one nonunit deletion. A nonunit peer exists since $\sum_{i\in S}L_i=d-1\ge p$. At $r=2$ divide evenly among the $p-2$ deletions, apart from the eight-run adjustment below. For a one-adjacency set, delete either peer endpoint of its unique adjacent pair and divide evenly when both endpoints are peers. If an endpoint is the mark, the other deletion receives the full amount.

Consider a first-layer set $S'$ having isolated flips, and write $\ell$ for its number of effective runs of length at least two. Its $p-2$ flipped sites have circular gaps $g\ge2$, with total slack $\sum(g-2)=4$. The number of gaps with $g\ge3$ equals $\ell$. Indeed each long effective run contains one collection of flipped sites connected by gaps of length two, and gaps of length at least three separate these collections. In particular $1\le\ell\le4$. There are $4-\ell$ independent extensions, by inserting a flip in the interior of a gap at distance at least two from its endpoints. There are $2\ell$ one-adjacency extensions, one at either end of each gap of length at least three. In each gap the one-adjacency charge is at most the sum of two half losses, plus a possible half-loss surcharge when the endpoint is the mark. Across all gaps there can be at most two half-loss surcharges.

The first-layer residual radius is $R=r+L_i$ for the deleted peer $i$ and hence is at least 2 when a loss is assigned. Its credit from $R_{S'}/H^4$ is at least $4+\ell$ at $R=2$, $10+4\ell$ at $R=3$, and $35+20\ell$ at $R\ge5$. Indeed $[q^0]W_{S'}=1$ and $[q]W_{S'}=\ell$, as a single shift is legal precisely at the exit of a long effective run. Every other coefficient in $R_{S'}$ is nonnegative. At $R=4$ the same argument gives $20+10\ell$, improved to at least 31 for $\ell=1$ by shifting three successive boundaries starting from the long run. For $\ell=2$, the bound improves to 44. Shifting both long exits is legal, and there is also a legal pair of shifts at a long run and its immediately following singleton. Thus $[q^2]W_{S'}\ge2$, supplying at least one extra unit of coefficient even after the possible subtraction of 1.

- **$R=2$.** Only unit deletions with $r=1$ are possible. The independent charge is at most $4-\ell$, and the one-adjacency charge at most $\ell+1$. Their sum is at most 5, covered by the credit.
- **$R=3$.** The charge from $r=1$ would be at most $2(4-\ell)+\ell+1=9-\ell$ if every eligible extension had $r=1$. Any active subset with $r=2$ has minimum length sum $d-2$, and contains every unit peer. It has at least one nonunit peer, because $d-2\ge p-1>|S|$. A destination at $R=3$ receives such a charge only by deleting a unit peer. Since that peer is the uniquely missing unit, there is at most one such incoming charge. For an independent extension, replacing its allowance of 2 by at most 8 raises the bound by at most 6. An adjusted eight-run charge of 9 raises it by 7 and occurs only when $\ell\ge2$. For a one-adjacency extension the replacement raises the bound by at most 7. When $\ell=1$, the sole long gap has length six and its one-adjacency extensions leave two singleton runs, so the replacement raises the bound by at most 5. In all cases the charge is at most the credit.
- **$R=4$ with $\ell\ge2$.** Bound each independent charge by 9 to allow the eight-run adjustment, and each one-adjacency loss by 8. The total charge is at most $9(4-\ell)+8\ell+8=44-\ell$. For $\ell=2$ this is below 44, and for $\ell\ge3$ it is below $20+10\ell$.
- **$R=4$ with $\ell=1$.** In the single gap of length six there are three independent extensions, two of the mark's color and one of the opposite color. The two one-adjacency extensions each have loss at most 6. They contribute at most 9 in total because the gap has at most one endpoint at the mark. For $p\ge5$ the total charge is at most $2\cdot5(p-1)/(p-2)+(6p-8)/(p-2)+9\le31$. For $p=4$, the same expression is 32. If the opposite-color extension has $r=2$, transfer one unit of its charge from this destination to the other deletion of its source. This other destination has $\ell\ge2$, since deleting the common endpoint of the two gaps of length three is the unique way for that source to yield a single long gap. Thus no source is adjusted twice. If the opposite-color extension is absent or has $r=1$, its charge is at most 2 and the total is already below 31.
- **$R\ge5$.** The bound $44-\ell\le43$ applies again and is below the credit.

All losses are covered by first-layer credits, leaving the positive empty-subset term untouched. This proves the strengthened radius bound.

## Exact replays

The [checker](quartet-adversary-replay.py) multiplies transfer factors and reproduces 6,323 lower-layer and 6,727 second-layer polynomials. Literal quartets agree with the resulting series at 150 first-layer profiles and at 55 profiles using the weighted charge. The charge fits in every one of 11,981 exact profile/radius checks, including 1,038 eight-run redirects. Run `python3.11 -B quartet-adversary-replay.py` from this directory. The exhaustive pure scans through [old length 25](quartet-adversary-length25.txt) and [old length 26](quartet-adversary-length26.txt) add 30,644,638 comparisons to the [previous record through 24](distinct-transitions.txt), for a total of 39,327,567, all strictly positive.

The strengthened radius bound is a written proof with an exact replay. The unrestricted four-distinct-run sign and the full cutoff-four Lean proof remain open.
