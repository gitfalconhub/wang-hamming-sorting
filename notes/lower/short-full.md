# Keeping the four-change credit for one and two blocks

This continues [the four-block calculation](four-slots.md) and [its three-block extension](three-slots.md). All notation, the same-weight comparison, $p\ge3$, proper radius $d=p+E-2$, and the hypothesis of at least six nonunit runs in the doubled core are unchanged. Here the doubled extras read
$$
  1^u0^{N-u},\qquad 0\le u\le N,
$$
possibly after reversing the core. Thus the orders are 10, 01, 1 or 0. If $u=0$ and the mark is the first extra, reverse the core **before** choosing representatives and optional pairs, so the mark index $i$ satisfies $i\ge2$. This is possible since $N\ge6$. Indices in the extra word start at one.

The following are computer-assisted bounds on the **actual gain** $g$, including the four-change term. They allow either mark and arbitrary lengths. The last column is the slope starting at $m=4$.

| Order | $g(0)$ | $g(1)$ | $g(2)$ | $g(3)$ | $g(4)$ | $g(5)-g(4)$ |
|---|---:|---:|---:|---:|---:|---:|
| 10 or 01 | 547 | 574 | 566 | 566 | 571 | 5 |
| 1 | 600 | 652 | 668 | 668 | 672 | 7 |
| 0 | 664 | 657 | 646 | 644 | 652 | 12 |

## Why the previous shortcut fails

For $q\ge0$ let $B=1(01)^q(011)^5$ and $B'=1(01)^q1(011)^5$. The mark is the last one of the initial $1(01)^q$. Take $M=3$ and $d=q+9$. At width zero the old gap and old credit vanish. After removing the four-change credit the gain is
$$
 H(0)=110+33q+7\binom q2-3\binom q3.
$$
Indeed the extra word has six ones, with $q$ optional pairs before its first bit. Only terms of pair degree at most three remain in $H$. Direct counts at $q=0,1,2,3$ determine the displayed polynomial. Its first negative value in this family occurs at $q=15$. At that point the old counts are both 213,053, the new actual and grouped counts are 192,419 and 222,254, and the credit is 29,860. Thus the reduced estimate gives $-25$ while the gain is $+29,835$. The [ordinary checker](../../checks/lower/ordinary.py) reproduces the counts and the reduced sign change. The witness rules out a general proof by dropping the entire credit.

## The exact expression

Use [the signed shell table](lower-radius.md#how-the-fees-change) and [the three-block adjustments](three-slots.md#changes-to-the-exact-count) with the following additional terms.

* A rank-one prefix can now reach $d+3$ on the new core. Add $(2M+3+IM)$ times the number of such prefixes of either orientation. The old maximum is $d+2$. The constant one-candidate can now reach $d+2$ and still has zero fee.
* If there are no zero extras, the doubled weight is $w=p+N=d+3$ and the old weight is $w-1$. Both grouped exterior lengths are $S=M+p-1$. Let $c_2(M)=(M+3)(3M+4)/2$. The net grouped charge is
$$
 P=c_2(S)+2S-(S+2)(w-2)-S(w-3)+\binom{w-3}2-c_2(M)-IS.
$$
The first five terms are the grouped offset-two fee. The actual constant refund at that offset is $c_2(M)$. The offset-one grouped difference is $-IS$ and the offset-zero terms cancel. This is of degree at most two in $p$ and the extra lengths together and affine in $m$ once $m\ge1$. With one or more zero extras keep the earlier charges.
* Retain $F(B')-F(B)$ in full. A rank-four 00 prefix of loss $\ell$ has score $d+5-\ell$ on $B'$ and $d+4-\ell$ on $B$. At width $m=0$ count new loss four only. As $m$ increases from zero to four add the new count at loss $4-m$ and subtract the old count at the same loss. This follows by taking the successive upper endpoints in the open distance interval defining $F$. Beyond four all contributions stabilize. The other rows are affine by then.

Apply the [optional-pair expansion](four-slots.md#2-an-expansion-in-freely-inserted-01-pairs). Six monochrome chunks isolating the mark exist as before. At order 10 there are four mandatory same-color boundaries and a mandatory terminal pair. Order 1 has five mandatory same-color boundaries and order 0 has five plus a terminal pair. Hence the base values of $p$ are 6, 6 and 7 respectively.

## A coefficientwise injection

Fix the multiset of active optional pairs. A pair is active if the prefix changes entering it or on its internal edge. For the credit, insert the missing extra into an old candidate, giving it the candidate bit **immediately preceding** the insertion. There is always a preceding position because the core contains an initial representative 1. This works also when inserting a zero before its representative zero. The candidate bit copied need not be the one on the old marked representative.

Rank, endpoints and the activity of every pair are preserved. In particular a change entering the following pair stays on that edge. The score increases by at most one and the strict upper distance threshold increases by one. Deleting the inserted position recovers the old prefix. This proves that each coefficient of $F(B')-F(B)$ in the optional-pair expansion is nonnegative. At degree four this is the whole coefficient. At degree three we sometimes need three additional new prefixes outside this image.

## The missing three prefixes

At degree three the triple payment is 4. By [the orientation calculation](four-slots.md#3-paying-for-all-cubic-coefficients), the rank-three net fee is at most 4 unless one orientation mismatches every extra, in which case it is at most 7. Fix such a perfect orientation of initial bit $s$. Each of the three active pairs takes exactly one change. The values on the extras are independent of which edge is used in each pair.

Add a fourth change on the edge entering extra $t$, which is distinct from all pair edges. For $s=0$ flip the suffix starting at $t$, and for $s=1$ flip the prefix strictly before $t$. The new endpoints are 00 in either case. Write $e_t$ for the center's bit there. The loss contributed by extra agreements and the newly added cut is
$$
 c=\begin{cases}
 N-t+1+[e_t=0],&s=0,\\
 t-1+[e_t=1],&s=1 .
 \end{cases}
$$
Indeed the flipped extras now agree, and the entering edge costs one for a downward change. With the new directions, each active pair independently still has one inferior placement. If $j$ of them use it, the score is $d+5-c-j$. Different choices give distinct rank-four candidates.

First choose $t$ with $c=2$.

| Initial bit | Condition | $t$ |
|---|---|---:|
| 0 | last extra is zero | $N$ |
| 0 | all ones | $N-1$ |
| 1 | second extra is one | 2 |
| 1 | second extra is zero | 3 |

Take $j=2$. There are three choices at score $d+1$. They are outside the injection whenever $m=0$ (empty old interval), $t=i$ (a change entering the inserted site), or the marked extra was not flipped (deletion removes a mismatch, leaving score $d$).

The remaining possibility is $m\ge1$ with a flipped mark different from $t$. Choose $t=i$ instead. For $s=0$ this is the last site of the all-one extras. For $s=1$ it is either site one of color one or site two of color zero. The all-zero word with mark one was reversed at the outset. Thus in every replacement $c=1$. Choosing $j=2$ or 3 gives four distinct candidates at $d+2$ or $d+1$, all in the new interval and all with a change entering the inserted site. In particular there are at least three additional prefixes. This pays the worst possible excess $7-4$.

This proves nonnegativity at all pair degrees at least three for each width. The slope coefficients at these degrees are zero because the credit and rank-three fees have stabilized and the triple slopes cancel. [ShortSlotProofs.choose_cut](../../WangSorting/Lower/ShortSlotProofs.lean) proves the choice of $t$ with its loss and mark conditions for every admissible input. The candidate construction and the injection are written arguments.

## Certification at pair degrees zero, one and two

Use the same [segment and difference procedure](four-slots.md#4-why-a-finite-computation-suffices-at-degrees-zero-through-two), now with segment lengths $1,2,3,4$ or $5+x$. A contributing rank-four prefix can have four agreements. Each free segment therefore has at least one mismatch, and the allocation factor for $v$ agreements and $c$ mismatching pieces is $\binom{4+x-v}{c-1}$. At pair degree $k\le2$ the rank-four length degree is at most $\lfloor(4-k)/2\rfloor\le3-k$. The lower ranks satisfy the preceding degree bounds. The only new rank-one term has an affine multiplier and the grouped charge has total degree at most two. Thus taking all differences through total degree $3-k$ is sufficient for the six coordinates in the table.

[The checker](../../checks/lower/slot_sweep.cpp) stores five loss counts in 24-bit fields in an unsigned 128-bit integer. Even the supplementary predictions use $N\le57$ and $p\le9$, so the fixed-rank count for one terminal bit is bounded by $\binom{73}4=1,088,430<2^{24}$. The highest unused bits do not flow downward. The weighted lower-rank sums fit signed 32-bit arithmetic, and the coordinate differences use signed 64 bits. No quadratic reserve is needed. All coefficient vectors were nonnegative. The table at the top gives coordinatewise degree-zero origin minima. The smallest positive-degree slope coefficients can be zero.

| Order | Shapes by degree | Coefficient vectors by degree |
|---|---|---|
| 10 | 30, 360, 2490 | 495,000 / 11,606,250 / 130,875,000 |
| 1 | 6, 72, 498 | 99,000 / 2,321,250 / 26,175,000 |
| 0 | 6, 72, 498 | 99,000 / 2,321,250 / 26,175,000 |

[An independent ordinary-volume checker](../../checks/lower/ordinary.py) matched 8,064 predictions at degrees zero through two. It separately checked all 12,348 multisets at degrees three and four with six chunks of one extra each, all marks and orders in the table, including the slope. These finite checks support the calculation. The injection and extra-cut argument supply the general high-degree proof.

[Three fixed-core families in Lean](../../WangSorting/Lower/ShortSlotProofs.lean) have the following unconditional minima for all $M\ge3$. The last example has its minimum at $M=6$.

| Core | Mark (one-based) | $d$ | Minimum |
|---|---:|---:|---:|
| 1011011011011001 | 1 | 9 | 547 |
| 1011011011011011 | 1 | 9 | 600 |
| 101001001001001001 | 2 | 10 | 644 |
