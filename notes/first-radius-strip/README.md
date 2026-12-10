# Wang’s cutoff-four comparison in the first radius strip

Partial research note by **gitfalconhub**, 11 December 2026.

Let $V_4(y,d)$ count the binary words within Hamming distance $d$ of $y$ that have at most four changes between linearly consecutive bits. Let $y^*$ group the ones of $y$ before its zeros. If $y$ has $m=2d-2\ge8$ circular runs and $2d<|y|$, the argument proves

$$
V_4(y,d)\le V_4(y^*,d)\le V_4(1^{|y|},d).
$$

The first inequality is the same-weight sorting comparison. The second follows from the earlier two-interval argument. The result allows arbitrary positive run lengths and any number of extra bits above the minimum proper length. [Wang’s original question](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint)

## Proof and verification

- The written proof groups four switches by the gaps between selected runs and pairs marked switches with exact-distance shell terms. The resulting bound handles $m\ge28$. [Proof](capped/quartet-first-strip-gap-charges.md)
- Exact certificates handle the smaller run counts. The prefix check for 22, 24, and 26 runs uses local bounds that are checked separately by integer arithmetic. An independent program also certifies these cases by grouping subset contributions. [Grouped certificate](capped/quartet-first-strip-intervals.md) · [Polynomial certificates](capped/quartet-first-strip-sparse.md)
- The Lean files verify the prefix certificates, supporting inequalities, gap identities, and the reduction from singleton growth to the first-strip word comparison. The transfer proof and the use of the local integer bounds are written mathematics. The general cutoff-four theorem and the unrestricted conjecture remain open. [Lean prefix certificate](capped/QuartetFirstStripGapCharges.lean) · [Lean word-count reduction](lean/FirstStripBridge.lean)

## Reproduce the checks

From this directory use Python 3.9 or later and a C++20 compiler.

~~~sh
python3 -B capped/check_first_strip_gap_charges.py
c++ -std=c++20 -O3 capped/check_first_strip_grouped.cpp -o /tmp/wang-grouped-strip
for p in 11 12 13; do /tmp/wang-grouped-strip "$p" 8 "$p"; done
c++ -std=c++20 -O3 capped/quartet-first-strip-sparse.cpp -o /tmp/wang-sparse-strip
/tmp/wang-sparse-strip 1 6 3 4
/tmp/wang-sparse-strip 7 7 3 3 --round-four
~~~

From the repository root, after building the project and its pinned Mathlib dependency, run the Lean checks.

~~~sh
lake env lean notes/first-radius-strip/capped/QuartetFirstStripGapCharges.lean
lake env lean notes/first-radius-strip/lean/FirstStripBridge.lean
lake env lean notes/first-radius-strip/lean/GroupedFirstStrip.lean
~~~

Written with research and formalization assistance from Codex. Earlier Antigravity work contributed the coefficient factorization used in the surrounding research. This note makes no claim about historical priority.
