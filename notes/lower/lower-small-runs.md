# An arbitrary number of singleton runs, with up to four other runs

A case of the [growth theorem](README.md) on Wang's fixed-weight comparison at cutoff four. The [full ledger](lower-radius.md) fixes the convention for the grouping gap $G$. This argument uses a different radius from the [previous public result](https://github.com/gitfalconhub/wang-hamming-sorting/blob/bb31c8985c4dcdd8e3bb531b55630f7812e9db2e/notes/marked-runs.md). The two programs here adapt the direct counter and the independent shell counter at that revision.

## Statement

Let $B$ begin and end with one and contain $p\ge3$ one-runs. Let $s\le4$ of its runs have length greater than one. Put $E=|B|-(2p-1)$ and $d=p+E-2$. Form $B'$ by copying a singleton run in $B$, of either color. For every $M\ge1$ with $2d<|B|+M$, put $m=M+2-E$. The gain
$$
A(m)=G(B'0^M,d)-G(B0^M,d)
$$
is at least **two**. The following sharper lower bounds are minima for the indicated number of longer runs, with the last column giving the constant forward difference from width four onward. Each column takes its own minimum. A dash means no positive padding is possible.

| $s$ | $m=0$ | $1$ | $2$ | $3$ | $4$ | $A(5)-A(4)$ |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | — | — | — | 2 | 2 | 0 |
| 1 | 17 | 7 | 4 | 5 | 5 | 0 |
| 2 | 11 | 6 | 13 | 16 | 18 | 0 |
| 3 | 12 | 28 | 38 | 46 | 49 | 1 |
| 4 | 38 | 66 | 88 | 104 | 119 | 2 |

The argument is computer-assisted. [Lean checks the transfer to every padding](../../WangSorting/Lower/LowerRadiusTransfer.lean) using the original ordinary counts. The degree bound below and the integer certificate have not been formalized in Lean.

## Why six coordinates suffice

Choose one representative per run. On these $2p-1$ alternating sites at most four changes give at most $p+2$ mismatches. The original height is at most $p+2+E=d+4$. The new height is at most $d+5$. For $m\ge4$ both lengths strictly exceed their height bounds plus $d$. The [public affine identity](../../WangSorting/MarkedRuns.lean) gives $A(m+2)-A(m+1)=A(m+1)-A(m)$. In Lean the variation lemma uses $d+1$ to supply the correct height, while the comparison and affine identity both use $d$. It suffices to check the five initial gains at admissible $0\le m\le4$ and the slope. Positivity of the padding requires $m\ge\max(0,3-E)$.

## The finitely many polynomial domains

Specify the $s$ longer runs and marked singleton, their order and colors. Reversal permits at most $\lfloor s/2\rfloor$ longer runs before the mark. Reversing the whole word and rotating back preserves every distance and the admissibility test, because the linear cutoff four is equivalent to the circular cutoff four. Place a virtual zero on either side. Between successive specified sites or runs put no filler for distinct colors, or one singleton of the opposite color for equal colors. Insert optional alternating pairs into each of the $g=s+2$ gaps. This gives every skeleton, with every additional pair increasing $p$ and $d$ by one. If the shortest skeleton has $p<3$, begin a domain at each distribution of the needed $3-p$ pairs. Every permitted longer skeleton lies above such a distribution.

For each longer run allow length $2,3,4,5$, or $6+x$ with $x\ge0$. The free parameters are the gap pair counts and the $u$ independent offsets of the runs of length at least six. The admissible widths are constant within each domain because a free length forces $E\ge5$.

## The degree argument

For fixed $m$ express the gain as a sum of products of binomial coefficients in the individual parameters. Let $a$ be the combined degree in gap pair counts and $b$ the combined degree in free lengths. The support lies in
$$
a+b\le3\qquad\text{or}\qquad (a,b)=(4,0).
$$

Use [the signed shell partition](../../WangSorting/Lower/LowerRadiusLedger.lean). The triple term has degree at most three. A given constant run supplies at most one site of a 101, and positions of the distinct contributing pairs in a gap give binomial coefficients. Fix an active height $d+h$, a positive score offset $j\ge h\ge1$ from $d$, and a candidate rank $r\le4$. Only $j\le5$ is possible on either side. The correction depends on $h-j$, the first bit, rank and padding.

Root the candidate at the mark or doubled pair. Traverse to either side, making each optional pair own the edge entering it and its internal edge. Deleting a pair with no change on those edges preserves rank and first and last bits, and subtracts one from both mismatch and radius. Even for an outer pair the retained neighbor has the same bit. Conversely, fixing the ordered types of the active pairs leaves a binomial choice of their positions. This uses at least $a$ changes.

The new feature at this radius is that at most **four** sites outside the representatives can agree with the candidate. Indeed the active score is at least $p+E-1$, representatives supply at most $p+2$, and there are at most $E+1$ extras. A run of length at least six must contain a mismatch, since otherwise at least five extras agree. Choosing such a mismatch as representative proves there are at most four agreements in that entire run. This is why length six replaces the earlier threshold five.

Fix all agreeing piece lengths and the color pattern in a free run, with $v\le4$ agreeing sites and $c\ge1$ mismatching pieces. The mismatching lengths sum to $6+x-v$. The number of choices is $\binom{5+x-v}{c-1}$, a polynomial also when no allocation is possible, since the upper argument is nonnegative. Increasing a mismatching length preserves $j$. The required $2(c-1)$ internal changes are disjoint from pair-owned changes. Thus $a+2b\le r$ for a prefix count. At ranks one and two the fee is at most linear in $M=E-2+m$. At ranks three and four it is constant. This gives the stated support.

For the constant-zero prefix the weight minus $d$ equals $2-E_0$ before copying, with one added for a copied one, where $E_0$ counts extra zeros of $B$. If a free zero-run occurs this is strictly negative, and otherwise it is fixed on the domain. The only possible nonzero rows have offsets zero, one and two, and each fee is at most quadratic. The constant-one prefix scores at most $d+2$ and has zero correction at offsets zero and one. For the shortened grouped prefix $1^w$, at most two candidate ones are possible. The three grouped fees in [the ledger](lower-radius.md#how-the-fees-change) have degree at most two in its length and padding. These arguments apply separately to each gap and also to the difference of widths five and four.

## Exact certificate

The supported index set is closed downwards, with $\binom{g+u+3}3+\binom{g+3}4$ indices. Evaluating at these same indices suffices. Forward differencing in each coordinate recovers each binomial-basis coefficient at zero since $\Delta\binom{x}{k}=\binom{x}{k-1}$. Every such coefficient was nonnegative. On the nonnegative integer orthant each factor is nonnegative, so the constant term is the exact minimum. The origin belongs to the domain. This proves all entries in the table, using the minimum across origins where that width is admissible.

| $s$ | Domains with length choices | Coordinate polynomials | Coefficients | Positive |
|---:|---:|---:|---:|---:|
| 0 | 5 | 15 | 225 | 138 |
| 1 | 50 | 270 | 10,350 | 7,257 |
| 2 | 550 | 3,278 | 258,104 | 163,443 |
| 3 | 4,000 | 24,000 | 3,450,432 | 1,843,245 |
| 4 | 60,000 | 360,000 | 86,757,120 | 39,772,275 |

The [C++ calculation](../../checks/lower/lower_marked_runs.cpp) works on full words, tracking the last candidate bit, changes and distance. Output gives 90,476,231 coefficients. The program prints the number of skeletons *before* the $5^s$ length choices. For every domain it reconstructs a validation point, checks that prediction against full words, and emits the core, mark and six coordinates. The [separate Python program](../../checks/lower/lower-shell-crosscheck.py) recomputes the predictions using literal prefix distances by first bit and rank, the mixed-tail polynomial, the grouped correction and the triple term. All 64,605 validation points agreed. Of these points 64,560 lie outside the interpolation set. The five points with no longer runs and the 40 points with one fixed-length longer run lie on that set. The proof of the coefficient signs uses the forward differences, independently of this check.

The direct program checks lengths through 128 and radii below 64. A cell is at most $\binom{127}r$ for $r\le4$, below the unsigned 32-bit limit. A volume is below $22,000,000$. Forward differences use at most four steps and each slope involves at most eight volumes. At most 412 coefficients and factors at most $7^4$ give a reconstruction bound $8\cdot22{,}000{,}000\cdot16\cdot412\cdot7^4<3\cdot10^{15}$ within signed 64-bit arithmetic.
