# Wang’s fixed-weight Hamming-ball inequality

For every binary word, grouping all its ones at the beginning maximizes the number of nearby words with at most two changes between consecutive bits, among centers with that same number of ones. This holds at every length and every integer Hamming radius strictly below half the length. Lean proves this case of Hailin Wang’s Remark 4 using the original linear word count. [Wang’s question](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint) · [Written proof](notes/cutoff-two.md) · [Lean theorem](WangSorting/Theorem.lean)

## What is proved

- **Cutoff two.** The declaration `WangSorting.wang_sorted_cutoff_two` is quantified over all centers and all proper radii. The [upstream adapter](WangSorting/UpstreamAudit.lean) spells out the sorted center in the counting definitions used by Left to Solve. The proof deletes adjacent 01 and restores it. A signed-walk inequality controls the change at every radius.
- **Cutoff four.** Lean proves an exact expression for the volume increase when 01 is inserted and the radius increases by one. It includes every contribution from pairs and quartets of circular boundaries. The fixed-weight maximum for *every* radius at this cutoff remains a research question. [Insertion identity](WangSorting/FourVolume.lean) · [Derivation and counterexample to comparing individual summands](notes/cutoff-four.md)
- **Cutoff four at radii zero, one and two.** The comparison holds for every word with any number of ones, whenever the radius is below half the length. The proof counts the possible flips around each center and uses a finite certificate at lengths five through nine. [Written counting proof](notes/four-radius-two.md) · [Lean theorem in the original definitions](WangSorting/FourCases.lean)
- **A recurrence for every cutoff at least three.** Appending 01 and comparing with the center formed by appending 00 gives an exact identity between four successive cutoffs for ordinary word volumes. At cutoff four it isolates a comparison involving neighbors whose last two bits agree. [Derivation](notes/two-bit-recurrence.md) · [Lean theorem](WangSorting/OddVolume.lean)
- **Six-run centers at all proper radii.** The written results include arbitrary placements of up to three minority bits at cutoff four and a six-run family with both symbol counts unbounded. An exact arithmetic certificate also covers every even cutoff when three alternating runs have lengths at most four and the intervening runs have arbitrary positive lengths. [Three minority bits](notes/four-singletons.md) · [Six-run cutoff-four proof](notes/four-six-runs.md) · [All-even certificate and proof](notes/six-fixed-runs.md)

## Checking the proofs

The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With elan, Git, Python 3.11 or newer, and the Mathlib cache available, run these commands from the repository root.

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
```

The axiom audit allows `propext`, `Classical.choice` and `Quot.sound`. The upstream check verifies the Git blob of the bundled upstream statement and compares both counting definitions to that source. Add `--fetch` to repeat the comparison against the upstream server. The cutoff-two enumerator checks every center and every allowed radius through length 16, giving 1,004,886 comparisons. The cutoff-four enumerator checks 31,514 insertion increments through length 14. The two-coordinate checker independently verifies 33,788 identities directly from ordinary words. The additional six-run proofs use polynomial arguments and exact Python checks. Their unbounded claims have written proofs and have not yet been formalized in Lean.

## Related public records

- The [separate Lean release for the cutoff eight below the length](https://github.com/gitfalconhub/wang-hamming-n-minus-8/releases/tag/v1.0.0) treats Wang’s original comparison with the constant center. Nine supporting Lean modules from that project are included here at its published revision `878a5f5f2bada8b839cecc214f88b75fd3d3ba3e`.
- [Left to Solve’s Wang page](https://lefttosolve.com/p/mo-491521) tracks the full conjecture. These releases cover parts of the question. The site also records [another contributor’s constant-center argument at cutoff two](https://lefttosolve.com/api/desk/board?problem=mo-491521&since=1507516) and [the four-run fixed-weight comparison at every even cutoff](https://lefttosolve.com/api/desk/board?problem=mo-491521&since=899944).

Published under **gitfalconhub** with research and formalization assistance from OpenAI Codex and mathematical review and exploration from Gemini workers in Antigravity. Historical priority for the fixed-weight cutoff-two theorem has not been established. The upstream counting definitions retain their [notice and Apache-2.0 license](third_party/left-to-solve/NOTICE).
