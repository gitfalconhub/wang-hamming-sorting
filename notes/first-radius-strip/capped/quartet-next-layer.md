# Four distinct changes one unit past the shortest-peer bound

Let $m=2p\ge8$, let the marked run have length one, and let $s_j$ be the sum of the $j$ shortest unmarked lengths. Assume the proper capped hypotheses of the [quartet reduction](distinct-transition-reduction.md). Then the pure four-distinct-run slope is strictly positive if
$$
d\ge p+2\quad\text{and}\quad s_{p-2}\ge d-3.
$$
This extends the previous [shortest-peer result](quartet-adversary-shortest-peers.md) by one unit away from the first run strip $d=p+1$.

## The layers

Use the normalized signed subset polynomials $R_S$ from the shortest-peer expansion. Put $k=p-2$. It suffices to consider $s_k=d-3$. Since $d\ge p+2$, this minimum sum exceeds $k$, so there are fewer than $k$ unit peers. In particular $s_{k+1}\ge d-1$, $s_{k+2}\ge d+1$, and all subsets of size at least $k+2$ contribute zero. The size-$(k+1)$ layer has residual radius at most one and nonnegative coefficient there.

For completeness, the coefficient at degree one can be read from the rank-one transfer at $q=0$ after extracting $-q$ at the mark. A flipped site with effective color $b$ has factor $e_b(e_b^T-te_{1-b}^T)$. An unflipped site has factor $(e_b+te_{1-b})e_b^T$. A mixed flip status inside either sorted color group gives a zero contraction. If the status is constant in each group, the sorted scalar trace has degree at most two, and its $t^4$ coefficient vanishes. In the alternating order let $f=|S|+1$ count flipped sites, including the mark, and let $e$ count flipped-to-flipped edges. Contraction of adjacent factors gives
$$
(-1)^e t^{2(p-f+e)}(1-t^2)^{f-e}.
$$
Indeed, two unflipped sites give $t$, two flipped sites give $-t$, an unflipped-to-flipped edge gives 1, and a flipped-to-unflipped edge gives $1-t^2$. There are $f-e$ edges of each mixed type. The negative from the extracted $-q$ cancels the subtraction of the alternating trace, so
$$
[q]R_S=(-1)^{f-p}\binom{f-e}{2-(p-f+e)},
$$
with the binomial taken as zero for an out-of-range index. In the size-$(k+1)$ layer $f=p$, giving the claimed sign.

The entire negative contribution therefore comes from the size-$k$ layer, with residual radius $r\in\{1,2,3\}$. The exact second-layer polynomials in the shortest-peer proof give these upper bounds for the magnitude of a contribution:

| Flipped positions | $r=1$ | $r=2$ | $r=3$ |
| --- | ---: | ---: | ---: |
| Isolated, all one color | $p-1$ | $5(p-1)$ | $14(p-1)$ |
| Isolated, both colors | $p-1$ | $6p-8$ | $20p-32$ |
| One adjacent pair, $j$ singleton effective runs | 1 | $8-j$ | $32-6j$ |

If there are two or more adjacent pairs, the layer term is zero.

## Assigning losses to the preceding layer

From an isolated flipped set delete a peer to reach the first nonempty layer. At $r=2,3$, divide the loss equally among all $k$ deletions. Thus a deletion has charge bounded by $5+5/k,14+14/k$ in the one-color cases and by $6+4/k,20+8/k$ in the two-color cases, respectively. At $r=1$, give every deletion one charge and one nonunit deletion the remaining charge. A nonunit exists since the subset length sum is $d-1>k$. From a set with one adjacent pair delete either endpoint of that pair, except that the mark cannot be deleted. Split this loss evenly if both endpoints are peers. A destination with an extension next to the mark then takes one extra half loss for that extension.

For a destination, let $R$ be its residual radius and $\ell$ its number of long effective runs. The $k$ isolated flipped sites, including the mark, have gaps of size at least two and total excess four over gaps of size two. Exactly $\ell$ of these gaps are long. Consequently the number of destinations with $\ell=1$ is $k$, and that with $\ell=2$ is $3\binom{k}{2}$: start at the mark and distribute the excess among the ordered gaps. There are $4-\ell$ independent extensions and $2\ell$ extensions with one adjacent pair. The latter come from adding a site at one end of a long gap.

The destination polynomial is $qW(q)$ with a possible subtraction of $q^3$. To count $W$, choose which of the four boundary switches occur at their outgoing run ends. A nonempty proper choice is legal precisely when every consecutive block of choices starts at the exit of a long effective run. Thus its coefficients at degrees zero, one, three and four are $1,\ell,\ell,1$. At degree two it has $\ell$ consecutive pairs and also one pair for each two opposite long exits. A subtraction is possible only when all flipped sites have the mark color. In that case the long effective runs all have the same color, so there are at most two and if there are two they are opposite. The following lower bounds on credit follow by division by $(1-q)^4$.

| Residual $R$ | $\ell=1$ | $\ell=2$ | $\ell=3$ | $\ell=4$ |
| --- | ---: | ---: | ---: | ---: |
| 2 | 5 | 6 | 7 | 8 |
| 3 | 14 | 18 | 22 | 26 |
| 4 | 31 | 50 | 69 | 88 |
| 5 | 60 | 104 | 148 | 192 |
| $\ge6$ | 105 | 190 | 275 | 360 |

### Residual radii two through four

At $R=2$ only a unit deletion with $r=1$ is possible. The isolated charge is at most $4-\ell$, and the adjacent charge at most $\ell+1$. Their sum is at most five.

At $R=3$ there are at most two $r=2$ extensions, since each deletes a unit. An $r=2$ source has length sum $s_k+1$ and can omit at most one unit. Otherwise replacing two of its nonunits by two omitted units would lower its sum by at least two, below the minimum $s_k$. The two replacements exist because globally there are fewer than $k$ units. A destination of such a source therefore misses at most two units. Apart from these exceptions, the $r=1$ charge would be at most $2(4-\ell)+\ell+1=9-\ell$. Replacing a single one of these charges by an $r=2$ charge increases the bound by at most seven, so the total is at most $23-\ell$. This covers $\ell=3,4$ and leaves possible deficits at most eight and three when $\ell=1,2$, respectively.

At $R=4$ an $r=3$ extension must delete a unit. Every minimum-weight size-$k$ source includes all units, so there is at most one such extension. Charging only at the $r=2$ bounds would cost at most $8(4-\ell)+8(\ell+1)=40$. The exceptional extension adds at most $32-8=24$ to this allowance. This covers $\ell=3,4$. For $\ell=1,2$ use the more precise gap configurations.

- With $\ell=1$, the unique large gap has size six. Its three independent extensions have colors giving two one-color sources and one two-color source. Either adjacent extension leaves two singleton effective runs. There is at most one mark endpoint, so the baseline charge from $r\le2$ is at most $2(5+5/k)+(6+4/k)+9=25+14/k$. The extra from an $r=3$ extension is at most $14+4/k$: compare $14+14/k$ to $5+5/k$ for a one-color isolated extension, $20+8/k$ to $6+4/k$ for a two-color isolated extension, and 20 to 6 for an adjacent extension. After credit the deficit is at most $8+18/k$.
- With $\ell=2$, the two long gaps have sizes $4,4$ or $5,3$. In the first case the independent extensions are one color, and all four adjacent extensions leave one singleton. The baseline is at most $2(5+5/k)+21\le36$. In the second case the two independent extensions are both mixed. The adjacent extensions in the gap of size five leave one singleton, and in the gap of size three leave two. The baseline is at most $2(6+4/k)+13+13/2\le36$, with at most one mark surcharge per gap. The exceptional extension adds at most 19, attained by the change from loss 7 to loss 26 in an adjacent extension. The deficit is at most five.

The singleton counts used here can also be read directly from the gap. Adding a flip next to an endpoint changes the last site in that endpoint's long effective run to the next effective color. The long run retains at least two sites. This preserves the singleton count if the neighbor is long, and removes one singleton otherwise. The gap configurations $6$, $4,4$, and $5,3$ give the counts above.

### Residual radii at least five

For $R\ge5$ allow every extension its $r=3$ charge, whether or not it actually has $r=3$.

- For $\ell=1$, the same geometry gives total charge at most $2(14+14/k)+(20+8/k)+30=78+36/k$. The deficit at $R=5$ is at most $18+36/k$, and at $R\ge6$ there is none.
- For $\ell=2$, the $4,4$ gaps give charge at most $2(14+14/k)+78=106+28/k$. The $5,3$ gaps give charge at most $2(20+8/k)+46+23=109+16/k$, using at most one surcharge per gap. This leaves a deficit of at most $\max(2+28/k,5+16/k)$ at $R=5$, and none at $R\ge6$.
- For $\ell=3$, there is one singleton effective run, so at most two adjacent extensions grow it. Of the six adjacent extensions, at most two cost 32 and all others cost at most 26. Including the two possible mark surcharges gives adjacent charge at most $(2\cdot32+4\cdot26)/2+32=116$. The one independent extension costs at most 24. This gives total at most 140, covered at $R\ge5$.
- For $\ell=4$ there are no independent extensions, and the adjacent charge is at most $32(4+1)=160$, covered at $R\ge5$.

## The empty-subset reserve

For $k\ge6$, all possible deficits together are bounded by
$$
k(18+36/k)+3\binom{k}{2}(5+16/k)
=\frac{15}{2}k^2+\frac{69}{2}k+12.
$$
The empty-subset credit is $(d-1)(2(d-1)^2+1)/3$, increasing in $d$. At $d=p+2=k+4$, its difference from the displayed charge bound is $(k-6)(4k^2+15k-7)/6$, positive for $k>6$. At $k=6$, the recipients with gaps of sizes $4,4$ have deficit at most $\max(5,2+28/k)$, strictly below the common $5+16/k$ allowance. There are $\binom{k}{2}>0$ such anchored gap vectors, including any inactive recipients whose deficit is zero. This also makes the total strictly less than the empty credit at $k=6$.

For $2\le k\le5$ this same comparison, using $\max(2+28/k,5+16/k)$, is already positive at $d=p+3$.

| $k$ | Full deficit allowance | Empty credit at $d=p+3$ |
| --- | ---: | ---: |
| 2 | 120 | 146 |
| 3 | 192 | 231 |
| 4 | 270 | 344 |
| 5 | 372 | 489 |

If $2\le k\le5$ and $d=p+2$, then $s_k=k+1$, so there are exactly $k-1$ unit peers. A destination with $R=5$ uses $k-1$ peers of total length $d-5=k-1$, and therefore there is at most one such destination. For all other destinations use $8+18/k$ and 5 as the respective deficit allowances for $\ell=1,2$. A single $R=5$ exception can increase that total by at most $10+18/k$, since this dominates both increases from the bounds at $R=5$. The resulting upper bounds are $68,103,309/2,1108/5$ for $k=2,3,4,5$, below the respective empty credits $85,146,231,344$. Thus the sign holds in these cases as well.

The proof uses part of the empty-subset credit. The stronger lower bound that retains the entire empty coefficient does fail at distance three from the shortest-peer sum. For instance $p=4$, $L=(1,2,2,2,2,2,2,2)$, $d=7$ gives pure slope $92$ and empty credit $146$.

## The first strip with exactly $p-2$ unit peers

The same argument works at $d=p+1=k+3$ when the number of unit peers is exactly $k$. The formerly allowed $r=3$ set is uniquely the set of all units. A size-$(k+1)$ subset has residual radius at most one, and higher layers vanish. A size-$k$ subset of residual two has one doubled peer and $k-1$ units, so the bound on $r=2$ extensions at a recipient of residual three remains valid. Residual radius at a first-layer recipient is at most four. The respective allowances for $\ell=1,2$ are $8+18/k$ and five, and there are no deficits for $\ell=3,4$.

For $k\ge4$, the total allowance is $k(8+18/k)+15\binom{k}{2}$. Its deficit from the empty credit, multiplied by six, is
$$
4(k-4)^3+27(k-4)^2+71(k-4)+36,
$$
which is positive. For $k=2,3$ use the smaller allowances of eight and three at residual radius at most three. The recipients of residual radius four contain only units, so there are at most $k$ such recipients. They can add at most $18/k$ per recipient, since the increase for $\ell=2$ is two. The total bounds are then $43,69$ for $k=2,3$, below the respective empty credits $44,85$.

## One more unit peer in the first strip

Suppose $d=p+1$ and there are exactly $p-1=k+1$ unit peers. The argument extends to $k\ge21$. Use the [nonnegative size-$(p-1)$ layer](quartet-five-layers.md#the-signs-of-the-three-upper-layers). The size-$p$ layer has weight at least $(p-1)+2=d$ and contributes zero, as does every larger layer. Keep the same assignment for the negative second layer. At $R=2$ there is again no deficit. Every $R=4$ recipient of a charge contains only units, and misses exactly two unit peers. There are at most $\binom{k+1}{2}$ such recipients, and each has at most two $r=3$ extensions because those extensions must add a unit.

At $R=4$, the deficit bounds by $\ell=1,2,3,4$ become $33,24,17,0$. For $\ell=1$, start with the baseline at most 32 calculated above, with each $r=3$ exception adding at most 16. For $\ell=2$, start at most 36 with increases at most 19. For $\ell=3$, at most two adjacency extensions grow the sole singleton, and these cost at most eight at $r\le2$. The other four cost at most seven. The first-layer allowance for adjacency is at most $(2\cdot8+4\cdot7)/2+8=30$, including the mark surcharges. There is one independent extension of charge at most eight. Starting from this total of 38, two corrections of at most 24 give a bound of 86 against credit 69. At $\ell=4$ the generic bound of $40+48=88$ suffices exactly.

Let $F_0$ contain the mark and every unit peer. If $F_0$ has an adjacent pair, every independent $R=4$ recipient must delete one endpoint of that fixed pair. There are at most $2k$ such recipients, since for each endpoint there are at most $k$ choices of the other unit to delete. At most $k$ recipients have $\ell=1$, so the aggregate $R=4$ deficit is at most $57k$. If $F_0$ is independent it fills the entire circle parity class of the mark. Then every $R=4$ recipient is homogeneous and every $r=3$ extension is independent and homogeneous. For $\ell=1$, the two homogeneous independent extensions can charge at most $14+14/k$ each, the mixed extension at most $6+4/k$, and the adjacent extensions contribute at most nine. The deficit is at most $12+32/k$. For $\ell=2$, the gaps have sizes $4,4$; the homogeneous independent extensions are again bounded by $14+14/k$ each, and the adjacent extensions cost at most 21. The deficit is at most $28/k$. There are at most $k$ recipients of the first type and at most $\binom{k+1}{2}$ of the second. The resulting bound $26k+46$ is at most $57k$.

At $R=3$, a recipient receiving a charge has exactly one doubled peer and $k-2$ units, so it misses three units and can receive at most three $r=2$ extensions. The bounds for $\ell=1,2$ are the old $r=1$ allowances $9-\ell$ plus at most 21, giving deficits at most 15 and 10. At $\ell=3$ there is one possible independent extension. If it has $r=2$, its charge is at most eight and at most two adjacent extensions can have $r=2$. With at most one mark surcharge available, their combined charge is at most $8+4$, with the other four adjacency charges together at most two. If the surcharge is used among the latter four instead, the bound is $8+5/2$ for the sum of all adjacency charges. Thus the full charge is at most 22. If the independent extension does not have $r=2$, then its charge is at most two, with at most three adjacent $r=2$ charges. Even with one mark surcharge, the combined bound is at most $2+8+4+4+3/2<22$. Therefore an $\ell=3$ deficit requires both gaps incident to the mark to be long. In this case the deficit is at most four: with an independent $r=2$ extension the maximal total is $8+8+8+2=26$, and otherwise it is at most $2+8+8+4+3/2<26$. Both marked gaps can be long in at most $3(k-2)$ anchored gap vectors with $\ell=3$, since there is one further long gap to choose, and the three positive excesses are a permutation of $2,1,1$. For $\ell=4$ there are no independent extensions, and the three $r=2$ charges plus five $r=1$ charges cost at most $8+8+4+5/2<26$, including the two possible surcharges.

The aggregate $R=3$ deficit is at most $15k+30\binom{k}{2}+12(k-2)$. Together with the $R=4$ allowance it is at most $15k^2+69k-24$. The difference of the empty credit and this allowance, times six, is
$$
4(k-21)^3+186(k-21)^2+2156(k-21)+474,
$$
positive for $k\ge21$. This proves the additional asymptotic case.

The first-strip cases with still more units, and those with exactly $p-1$ units at $p<23$, remain outside these arguments. The exact charge calculation and checks of the leading coefficient are in [quartet-next-layer.py](quartet-next-layer.py). [QuartetNextLayer.lean](QuartetNextLayer.lean) verifies the final reserve inequalities.
