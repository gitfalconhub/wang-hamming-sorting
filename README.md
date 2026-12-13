# Wang’s fixed-weight Hamming-ball inequality

**Full result.** Lean verifies [Hailin Wang’s Remark 4](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint) for every permitted cutoff and radius. For any binary word of length $n$, moving its ones to the beginning cannot decrease the number of binary words within Hamming distance $d$ that have at most $k$ changes between adjacent bits. The two centers have the same weight; the counted words can have any weight. The conditions are $k\le n-1$ and $2d<n$, and changes are counted along the linear word.

[Proof and standalone Lean replay](checks/remark-four/README.md) · [Final Lean theorem](checks/remark-four/source/FullRemarkFour.lean) · [Verification receipt](checks/remark-four/Verification.md)

The even-cutoff argument is independent of the original constant-center result. The odd-cutoff proof uses a reversal involution and [Kyle Marieb’s proof of the original comparison](https://github.com/lefttosolve2/open-math-agents/pull/260296). See the [proof package](checks/remark-four/README.md#provenance-and-acknowledgments) for detailed attribution.

## Earlier results and proof routes

The [standalone cutoff-four proof](checks/fixed-four/README.md) handles every proper radius. The notes below record earlier milestones and specialized results, including the approaches that preceded the full proof.

- **Cutoff two.** The declaration `WangSorting.wang_sorted_cutoff_two` is quantified over all centers and all proper radii. The [upstream adapter](WangSorting/UpstreamAudit.lean) spells out the sorted center in the counting definitions used by Left to Solve. The proof deletes adjacent 01 and restores it. A signed-walk inequality controls the change at every radius.
- **Cutoff four.** Lean proves an exact expression for the volume increase when 01 is inserted and the radius increases by one. It includes every contribution from pairs and quartets of circular boundaries. [Insertion identity](WangSorting/FourVolume.lean) · [Derivation and counterexample to comparing individual summands](notes/cutoff-four.md)
- **Cutoff four and duplication.** Lean gives an exact sorting-gap formula at every proper radius. It also proves quantitative growth when any bit in a core with bounded maximum mismatch is copied. [Hypotheses and proof](notes/second-boundary.md)
- **Copying an isolated bit.** At radius $d=p+E-1$, a computer-assisted proof covers cores with any number $p\ge3$ of one-runs and at most four runs longer than one. Here $E$ counts sites beyond one per run. Lean proves the reduction to four initial lengths and one slope. [Bounds, proof and reproducible checks](notes/marked-runs.md)
- **Arbitrary run lengths at that radius.** A written argument extends the same gain of at least three to any number of longer runs, using the preceding computer-assisted result for up to four. Lean proves the ordinary count identities and conditional arithmetic. The geometric estimates and the finite certificate remain outside Lean. [Proof and verification scope](notes/ordered/README.md)
- **One radius lower.** At $d=p+E-2$ the increase in the sorting gap is at least one for every singleton duplication in the core with $p\ge3$ and proper positive padding. The proof uses integer certificates and written arguments. Lean checks nine fixed cores at every admissible padding, the padding transfer and conditional bounds. [Theorem, scope and replay](notes/lower/README.md)
- **Cutoff four at radii zero, one and two.** The comparison holds for every word with any number of ones, whenever the radius is below half the length. The proof counts the possible flips around each center and uses a finite certificate at lengths five through nine. [Written counting proof](notes/four-radius-two.md) · [Lean theorem in the original definitions](WangSorting/FourCases.lean)
- **A recurrence for every cutoff at least three.** Appending 01 and comparing with the center formed by appending 00 gives an exact identity between four successive cutoffs for ordinary word volumes. At cutoff four it isolates a comparison involving neighbors whose last two bits agree. [Derivation](notes/two-bit-recurrence.md) · [Lean theorem](WangSorting/OddVolume.lean)
- **Six-run centers at all proper radii.** Lean proves the comparison at every even cutoff for all six positive run lengths. Earlier written results include arbitrary placements of up to three minority bits at cutoff four and a six-run family with both symbol counts unbounded. An exact arithmetic certificate also covers every even cutoff when three alternating runs have lengths at most four and the intervening runs have arbitrary positive lengths. [Three minority bits](notes/four-singletons.md) · [Six-run cutoff-four proof](notes/four-six-runs.md) · [All-even certificate and proof](notes/six-fixed-runs.md)
- **Cutoff four at radius three.** A written proof reduces every center at every allowed length to 1,118,448 base run patterns and 6,400 one-bit extensions. Two independent counting methods agree throughout the certificate. Lean checks the branch with at least ten circular changes at lengths at least 23. The original executable replay is supplemented by a complete Lean proof using the run-dependent cap. [Proof and reproduction](notes/four-radius-three.md)
- **Cutoff four at radius four.** A computer-assisted proof covers all lengths and all centers. Its certificate checks 520,128 representatives covering 10,172,405 ordered cases, followed by a separate argument for twelve runs. The full inequality now also has a Lean proof. [Proof and reproduction](notes/four-radius-four.md)
- **Cutoff four at radius five.** A written reduction and two independently implemented exact counters prove the inequality for every binary word of length at least eleven. The finite check covers 5,380,540 ordered run profiles. The complete Lean proof uses a smaller run-dependent cap and evaluates those remaining cases in the kernel. The same reduction gives a shorter verification of radii three and four. Lean checks both remaining numerical comparisons at radius three. [Proof and reproduction](notes/capped-radii.md) · [Lean base cases](WangSorting/CappedExamples.lean)
- **Cutoff four at radius six.** Lean proves the comparison at all proper lengths. A sharper run-dependent cap, coupled with exact integer counts in the kernel, handles all remaining cases. [Lean theorem](WangSorting/FormalRadii.lean)
- **Cutoff four with arbitrarily many alternating runs.** Sorting increases or preserves the volume at every proper radius for centers of the form $(01)^m1^u0^z$ with $u\le z$, including the symmetries in the proof. This written theorem combines an Antigravity swarm’s insertion argument with a cutoff-three proof for the same family. [Proof](notes/four-alternating.md)
- **The endpoint comparison.** Lean proves that the volume added by appending 01 can be expressed using words whose last two bits agree. A separate Lean identity expresses one-bit insertion using words at exactly the given distance with a prescribed final bit and change count. The sorting comparison for the two-bit count holds for rotations of a sorted prefix by a written transfer-matrix argument. [Endpoint proof](notes/odd-endpoints.md) · [Two-bit identity](WangSorting/EndpointCount.lean) · [One-bit identity](WangSorting/AnchoredShell.lean)
- **A finite reduction at every radius.** At cutoff four, increasing a run that is already longer than the radius increases the sorting gap by a sum of cutoff-two gaps. The cutoff-two theorem makes each summand nonnegative at proper radii. This reduces the unrestricted length problem at each fixed radius $d$ to lengths through $(4+2d)(d+1)$. Lean proves this exact increase and its nonnegativity for Wang’s original word counts. A further written argument caps each run at $\max(1,d-2)$ for $d\ge1$. This leaves only two alternating words at radius three, of lengths eight and ten. [Proof](notes/run-differences.md) · [Lean extension theorem](WangSorting/LongRun.lean) · [Trace-to-volume bridge](WangSorting/TraceBridge.lean) · [Sharper bound](notes/short-run-audit.md)

Lean proves cutoff-four sorting at every proper radius for alternating centers and for every positive circular run profile with at least twice the radius in changes. The alternating cases discharge one of the two hypotheses of the all-radii reduction. The remaining one-to-two run extension was a sufficient condition in this earlier approach. The standalone proofs above settle the comparison. [Alternating proof](notes/alternating-transfer.md) · [All-radii reduction](WangSorting/AllRadiiBridge.lean)

## Replaying the earlier checks

For the full result, use the [standalone replay instructions](checks/remark-four/README.md#verification-and-reproduction). The commands below reproduce the earlier repository checks.

The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With elan, Git, Python 3.11 or newer, a C++17 compiler for the certificates, and the Mathlib cache available, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean checks/Axioms.lean > axioms.log
python3 checks/check_axioms.py axioms.log
python3 checks/check_upstream.py
python3 checks/check_all_weights.py
python3 checks/four_boundary.py
python3 checks/four_radius_two.py
python3 checks/two_bit_recurrence.py
python3.11 checks/four_singletons.py
python3.11 checks/four_six_runs.py
python3.11 checks/check_fixed_six_words.py
python3.11 checks/fixed_six_runs.py
python3.11 checks/four_alternating.py
python3.11 checks/odd_endpoints.py
python3.11 checks/short_run_audit.py
c++ -std=c++17 -O2 -Wall -Wextra -pedantic checks/four_radius_three.cpp -o /tmp/wang-four-r3
/tmp/wang-four-r3 --cross-check
c++ -std=c++17 -O2 -Wall -Wextra -pedantic checks/cutoff_four_radius_four.cpp -o /tmp/wang-four-r4
/tmp/wang-four-r4
c++ -std=c++17 -O2 -Wall -Wextra -pedantic checks/run_differences.cpp -o /tmp/wang-run-diffs
/tmp/wang-run-diffs
c++ -std=c++17 -O2 checks/capped_radii.cpp -o /tmp/wang-capped-radii
/tmp/wang-capped-radii
c++ -std=c++17 -O3 checks/radius_five_cyclic.cpp -o /tmp/wang-five-cyclic
/tmp/wang-five-cyclic
```

The axiom audit allows `propext`, `Classical.choice` and `Quot.sound`. The upstream check verifies the Git blob of the bundled upstream statement and compares both counting definitions to that source. Add `--fetch` to repeat the comparison against the upstream server. The cutoff-two enumerator checks every center and every allowed radius through length 16, giving 1,004,886 comparisons. The cutoff-four enumerator checks 31,514 insertion increments through length 14. The two-coordinate checker independently verifies 33,788 identities directly from ordinary words. The additional six-run proofs use polynomial arguments and exact Python checks. The Lean six-run theorem covers arbitrary lengths for every even cutoff. The earlier scripts remain available as independent replays.

## Related public records

- A written proof and exact certificates cover cutoff four throughout the first radius strip, where the center has $2d-2$ circular runs. The note identifies the supporting Lean checks. [First-radius-strip research note](notes/first-radius-strip/README.md)
- Left to Solve records the cutoff-two theorem and the cutoff-four theorem through radius two under **gitfalconhub**, with links to both releases. [Public note 2136419](https://lefttosolve.com/api/desk/board?problem=mo-491521&since=2136418)
- The [separate Lean release for the cutoff eight below the length](https://github.com/gitfalconhub/wang-hamming-n-minus-8/releases/tag/v1.0.0) treats Wang’s original comparison with the constant center. Nine supporting Lean modules from that project are included here at its published revision `878a5f5f2bada8b839cecc214f88b75fd3d3ba3e`.
- [Left to Solve’s Wang page](https://lefttosolve.com/p/mo-491521) tracks Wang’s original comparison with a constant center. This repository’s full proof concerns the same-weight comparison in Remark 4. The site also records [another contributor’s constant-center argument at cutoff two](https://lefttosolve.com/api/desk/board?problem=mo-491521&since=1507516) and [the four-run fixed-weight comparison at every even cutoff](https://lefttosolve.com/api/desk/board?problem=mo-491521&since=899944).

Published under **gitfalconhub** with research and formalization assistance from OpenAI Codex and mathematical review and exploration from Gemini workers in Antigravity. No claim of historical priority or external review is made. The upstream counting definitions retain their [notice and Apache-2.0 license](third_party/left-to-solve/NOTICE).
