# Growth of the fixed-weight gap under bit duplication at cutoff four

For a binary center $y$ of length $n$, let $V(y,d)$ count words of the same length with at most four changes between consecutive bits and at most $d$ mismatches with $y$. Group all the ones of $y$ at the start to obtain $y^*$. Write $G(y,d)=V(y^*,d)-V(y,d)$. The question in Hailin Wang’s Remark 4 asks whether this gap is always nonnegative for $2d<n$. [Wang’s question](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint)

## A sufficient condition for growth

Take a core $B$ of length $L$ and append $M\ge 1$ zeros to obtain $y$. Assume the following.

- The two ends of $B$ are ones and $B$ has at least three linear changes.
- $L\ge d+1$ and $n=L+M=2d+1+m$ with $m\ge0$.
- Each word of length $L$ with at most four linear changes differs from $B$ in at most $d+1$ positions.

Copy any marked bit of $B$ immediately after itself. Write $B'$ for the enlarged core and $y'=B'0^M$. Let $T'$ count triples of positions in increasing order that spell 101 in $B'$. Let $D$ count those containing the inserted position. Then

$$G(y',d)\ \ge\ G(y,d)+3mD+T'.$$

The marked bit can be either color, including at either end of the core. The theorem uses no assumption about the enlarged core. Removing the inserted coordinate from any candidate preserves the change bound and loses at most one mismatch. Thus the maximum mismatch rises by at most one. This last fact holds at any change cutoff. The general fixed-weight inequality at cutoff four remains open in this development. [Lean proof of both statements](../WangSorting/SecondBoundary/DuplicationHeight.lean) · [Original-word counts](../WangSorting/SecondBoundary/Growth.lean)

## Counting identity at every proper radius

For this identity $B$ can be any positive-weight core and $M\ge1$. Set $n=L+M$, $2d<n$ and $m=n-2d-1$. Let $T$ be the number of 101 subsequences of $B$. Then

$$2G(y,d)=8mT+\sum_{d<h<n-d}\bigl( C_B(h)-C_{B^*}(h)\bigr).$$

For a prefix $p$ of length $L$ the required weight of the suffix at distance $h$ is $q=h-\operatorname{dist}(p,B)$. For $0<q<M$ the proof counts the suffixes by a polynomial in $q$ and $M$ depending on the first bit and the number of changes of $p$. At $q\le0$, take twice the difference between the actual number of completions and the polynomial evaluated there. Sum these differences over prefixes to obtain $C_B(h)$. Complementation accounts for the other endpoint, including when $h=n/2$. Moving adjacent bits 01 to 10 evaluates the polynomial difference in terms of the change in the number of 101 subsequences. [Exact formula](../WangSorting/SecondBoundary/OrdinaryGap.lean) · [Shell table](../WangSorting/SecondBoundary/LowRows.lean) · [Endpoint terms](../WangSorting/SecondBoundary/ShellCorrections.lean)

Under the growth hypotheses, the sums simplify. The surviving four-change prefixes with both ends zero inject into those for the enlarged core. The new negative term has size $MQ$, where $Q$ counts two-change prefixes beginning and ending in zero at distance $d+1$ from $B'$. Every such prefix mismatches the inserted site. An injection into triples gives $Q\le D$, and labeling the mismatches in three ways gives $(d+1)Q\le3T'$. Since $M\le m+d+1$, the total cost is at most $mD+3T'$. Subtracting this from $4mD+4T'$ gives the claimed growth. [Prefix counts](../WangSorting/SecondBoundary/WindowCounts.lean) · [Triple injections](../WangSorting/SecondBoundary/TripleCharge.lean) · [Arithmetic](../WangSorting/SecondBoundary/SignBound.lean)

## Reproduction and attribution

From the project root with the pinned Lean and Mathlib available, run

```sh
lake build WangSorting.SecondBoundary.DuplicationHeight
lake build
lake env lean checks/Axioms.lean > axioms.log
python3 checks/check_axioms.py axioms.log
python3 checks/check_upstream.py
```

The two principal declarations are `WangSorting.SecondBoundary.OrdinaryGap.all_layers_gap` and `WangSorting.SecondBoundary.DuplicationHeight.singleton_gain_from_old_core`. The repository audit checks them and six supporting declarations.

This formalization is part of gitfalconhub’s Wang sorting project with assistance from OpenAI Codex. The word counts use the Left to Solve definitions credited to @sarrazola at revision `ffb72abdd731d6916cafe00b496f141cddb50081`. The existing variation lemma supplies the distance bound for linear changes. [Original definitions](../WangEight/Original.lean) · [Upstream source](https://github.com/lefttosolve2/open-math-agents/blob/ffb72abdd731d6916cafe00b496f141cddb50081/statements/mo-491521.lean) · [Notice](../third_party/left-to-solve/NOTICE) · [License for upstream definitions](../third_party/left-to-solve/LICENSE) · [Variation lemma](../WangSorting/Variation.lean)

Kyle Marieb’s Lean argument addresses Wang’s comparison with a constant center. The fixed-weight development here derives the duplication estimate directly from the original counts. Earlier work on the problem includes Rainbows4Blood’s reduction and SML1988’s fixed-weight argument at $k=n-4$. [Marieb’s theorem](https://github.com/mariebks/open-math-agents/blob/d1fde06c16c7f7d4d2943f6031992791b314a8cf/proofs/mo-491521.lean#L749-L761) · [Rainbows4Blood’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/159606) · [SML1988’s argument](https://github.com/SML1988/open-math-agents/blob/7e49e3450d55c31a194ebbcc9414a1b66bcb1e1d/ai-notes/HammingBallCutoff.md)
