# Copying a singleton when up to four other runs have arbitrary lengths

Consider Hailin Wang’s [fixed-weight question in Remark 4](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint) at cutoff four. Write $V(y,d)$ for the number of binary words of length $|y|$ with at most four linear changes and at most $d$ mismatches with $y$. Let $G(y,d)=V(y^*,d)-V(y,d)$, where $y^*$ moves the ones of $y$ to the start.

## Result

Take a core $B$ beginning and ending with one and having $p\ge3$ runs of ones. Let $E=|B|-(2p-1)$ and $d=p+E-1$. Choose any run consisting of a single bit, of either color, in $B$. Duplicate that bit to obtain $B'$. Append $M=E+m\ge1$ zeros to both, with $m\ge0$. This is precisely the condition $2d<|B|+M$ with positive padding.

If at most four runs of $B$ have length greater than one, then

$$
A(m)=G(B'0^M,d)-G(B0^M,d)\ \ge\ 3.
$$

The number of singleton runs and the other run lengths are unbounded. Each gap compares its center with a grouped center of its own weight. The following are the minima for exactly $s$ runs of length greater than one in the original core. For $m\ge3$ the gain equals $A(3)+(m-3)(A(4)-A(3))$. The minima in different columns may be attained by different cores.

| $s$ | $A(0)$ | $A(1)$ | $A(2)$ | $A(3)$ | $A(4)-A(3)$ |
|---:|---:|---:|---:|---:|---:|
| 0 | inadmissible | 3 | 4 | 4 | 0 |
| 1 | 3 | 6 | 10 | 13 | 1 |
| 2 | 12 | 21 | 30 | 37 | 2 |
| 3 | 36 | 56 | 70 | 83 | 5 |
| 4 | 86 | 126 | 160 | 184 | 9 |

**Verification scope.** This is a computer-assisted result at the displayed radius. [Lean](../WangSorting/MarkedRuns.lean) proves the reduction to the first four widths and one slope in the original counts. The polynomial argument below and the [integer calculation](../checks/four_marked_runs.cpp) supply the hypotheses of that reduction. Those two parts have not been formalized in Lean. The result is a step toward the general fixed-weight comparison.

## Padding reduction

Put $n=|B|+M$. Any candidate prefix with at most four changes mismatches $B$ at most $H=d+3$ times. Indeed its complement must differ from $B$ on at least $p-3$ sites, since flipping a site changes at most two incident edges and $B$ has $2p-2$ changes. After duplication the bound is $H+1$, by deleting one copy from the candidate.

For any positive-weight core with height bound $H$, its gap has zero second difference in $M$ once $n>d+H$ and $2d<n$. To see this, use the [shell identity](second-boundary.md) with the grouped word split into its $w$ ones and $M+z$ zeros, where $w,z$ are the core counts. The [grouped polynomial identity](../WangSorting/SecondBoundary/OrdinaryGap.lean) justifies changing the split. Both lower corrections vanish at heights above $H$, since $w\le H$. The remaining sum has fixed range $d<h\le H$. At each height only the all-zero prefix can give a quadratic term in the padding. Its coefficient in the doubled lower correction is $\max(1+w-h,0)$ on both sides. The quadratic terms cancel.

This applies to both cores from $m=3$ onward. The Lean declarations `pad_affine`, `run_bound`, `gain_affine`, `terminal_slope` and `transfer` give the reduction. The separate `step_from_height` identifies the eventual increment of a single gap with a sum of cutoff-two gaps.

## Parameterizing the cores

List the $s$ longer runs and the marked singleton in order. Give each any color. Reversal allows the mark to have at most $\lfloor s/2\rfloor$ long runs before it. Indeed reversal preserves the counts, and rotating the exterior zeros back to the end preserves them too. At cutoff four a word has at most four linear changes exactly when it has at most four circular changes, since the circular total is even.

Place a virtual zero at each end. Between consecutive specified colors put the shortest alternating filler of singleton runs. It is empty for different colors and contains the opposite color for equal ones. Every other possible filler is obtained by adding alternating pairs. There are $g=s+2$ gaps. Each added pair raises $p$ and $d$ by one, leaving $E$ unchanged. If the shortest core has $p<3$, distribute $3-p$ mandatory pairs among the gaps in all possible ways first. The resulting domains may overlap.

For each longer run take length 2, 3, 4, or $5+x_i$ with $x_i\ge0$. Write $q_j\ge0$ for the optional pair counts. In each domain we expand in products of $\binom{q_j}{\alpha_j}$ and $\binom{x_i}{\beta_i}$. Set $a=\sum_j\alpha_j$, $b=\sum_i\beta_i$.

## A joint degree bound

For each fixed $m$ the gain is supported on

$$
a+b\le3 \quad\text{or}\quad (a,b)=(4,0).
$$

We prove this using the [lower correction polynomials](../WangSorting/SecondBoundary/ShellCorrections.lean). The certificate itself counts ordinary words directly. For either core the shell heights are $d+h$ with $1\le h\le m$ before duplication and $1\le h\le m+1$ afterwards. A prefix can contribute a lower correction only if its mismatch is $d+j$ for some $j\ge h$. The distance bound above gives $j\le4$.

**Nonconstant prefixes.** Fix the first bit, the change count $r\le4$ and $j$. Root the candidate at the marked site, using both copies as the fixed center after duplication. Traverse each side outward. Each optional pair owns its entering edge and its internal edge. Deleting a pair with no change on either edge removes one mismatch and decreases $d$ by one, preserving $j$, candidate endpoints and change count. This works even for an outermost pair because the candidate is constant across both owned edges. For fixed ordered types of the remaining pairs, their choices of positions give the factors $\binom{q_j}{\alpha_j}$. These pairs use at least $a$ changes.

Choose one representative from each run. On these alternating sites the candidate has at most $p+2$ mismatches by the same change argument. Outside the representatives there are $E$ or $E+1$ sites, with at most three agreements because the total mismatch is at least $p+E$. A run of length at least five must therefore contain a mismatch. Choosing such a mismatch as its representative leaves at most three agreements in the entire run.

Fix the endpoints, agreement block sizes and block order in each free run. If $v_i\le3$ sites agree and $c_i\ge1$ blocks mismatch, their positive lengths have sum $5+x_i-v_i$. The number of allocations is

$$
\binom{4+x_i-v_i}{c_i-1}.
$$

This polynomial also gives zero for infeasible short lengths. Lengthening a mismatch block increases the mismatch and $d$ equally. The degree is $c_i-1$, and separating these blocks uses at least $2(c_i-1)$ internal changes, disjoint from all pair-owned edges. Thus each prefix count satisfies $a+2b\le r$. For $r=1,2$ its lower correction multiplier is at most affine in $M=E+m$. For $r=3,4$ it is constant, since the required suffix weight $h-j$ is fixed. This proves the asserted support for the nonconstant rows.

**Remaining terms.** The triple count in the shell identity has total degree at most three. Classify a 101 subsequence by which optional pairs supply its sites. Each constant run can supply at most one of its three positions. The number of choices is a product of binomial coefficients for pairs and linear factors for free runs, of total degree at most three.

For the constant-zero prefix let $w_*$ denote the weight of the core on the side under consideration. Before duplication $w_*-d=1-E_0$, where $E_0$ is the excess length in zero runs. After duplication add one if the mark is a one. The cases $w_*\le d$, $w_*=d+1$ and $w_*=d+2$ are fixed on each domain, since a free zero run already has at least four extra sites. Thus every active constant-zero correction is quadratic at most. For the constant-one candidate the mismatch is at most $d+1$ and the correction at required suffix weight zero vanishes.

In the grouped split the prefix is all ones. Only candidates with at most one one can reach $d+1$ mismatches. The all-zero candidate again gives degree at most two. A single one requires $w_*=d+2$ and suffix weight zero. The two endpoint choices have zero correction, and the $w_*-2$ interior choices each have a correction linear in the grouped padding. This settles the remaining terms and the degree claim. Subtracting the formulas at 4 and 3 preserves the same support for the slope.

## Certificate

With $u$ free lengths the allowed index set is downward closed and has $\binom{g+u+3}{3}+\binom{g+3}{4}$ elements. Evaluate on these same index points, then take successive forward differences at the origin in every variable. This recovers every coefficient in the binomial basis. Since each is nonnegative, the constant term gives the minimum in the domain. The origin itself is an allowed core, proving sharpness.

| Longer runs | Domains including length choices | Coefficients | Strictly positive |
|---:|---:|---:|---:|
| 0 | 5 | 300 | 213 |
| 1 | 40 | 7,750 | 5,361 |
| 2 | 352 | 142,450 | 84,948 |
| 3 | 2,048 | 1,520,800 | 759,232 |
| 4 | 24,576 | 30,650,880 | 13,155,264 |

The C++ program counts by final bit, number of changes and distance. Each next candidate bit either continues the last bit or adds one change. The program evaluates both ordinary volumes at each length. It checks the minima and all 32,322,180 coefficients and reconstructs one additional point beyond the interpolation set per domain. A [second program](../checks/check_marked_runs.py) independently verifies those 27,021 extrapolations using prefix counts indexed by the first bit, signed shell corrections and triple counts.

The sampled words have length at most 128, checked at runtime. A single unsigned 32-bit cell is bounded by $\binom{127}{r}$ for $0\le r\le4$, and each volume by $2\sum_{r=0}^4\binom{127}{r}<22{,}000{,}000$. The signed 64-bit reconstruction is bounded in absolute value by $8\cdot22{,}000{,}000\cdot16\cdot412\cdot7^4<3\cdot10^{15}$, allowing eight volume terms, four differences, every grid point and the largest evaluation factors.

## Reproduction

Run the following commands from the repository root. The Lean checks are included in the repository audit. Run the C++ and Python checks separately.

~~~sh
lake build
lake env lean checks/Axioms.lean > axioms.log
python3 checks/check_axioms.py axioms.log
c++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic checks/four_marked_runs.cpp -o /tmp/four_marked_runs
/tmp/four_marked_runs --records > /tmp/marked-records.txt
python3 checks/check_marked_runs.py < /tmp/marked-records.txt
~~~

This work is part of gitfalconhub’s Wang sorting project with assistance from OpenAI Codex. See [the underlying identity and attribution](second-boundary.md) for the history of the question and the upstream definitions.
