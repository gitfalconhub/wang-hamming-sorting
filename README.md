# Wang’s fixed-weight Hamming-ball inequality at cutoff two

For every binary word, grouping all its ones at the beginning maximizes the number of nearby words with at most two changes between consecutive bits, among centers with that same number of ones. This holds at every length and every integer Hamming radius strictly below half the length. Lean proves this case of Hailin Wang’s Remark 4 using the original linear word count. [Wang’s question](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint) · [Written proof](notes/cutoff-two.md) · [Lean theorem](WangSorting/Theorem.lean)

## What is proved

- **Cutoff two.** The declaration `WangSorting.wang_sorted_cutoff_two` is quantified over all centers and all proper radii. The [upstream adapter](WangSorting/UpstreamAudit.lean) spells out the sorted center in the counting definitions used by Left to Solve. The proof deletes adjacent 01 and restores it. A signed-walk inequality controls the change at every radius.
- **Cutoff four.** Lean proves an exact expression for the volume increase when 01 is inserted and the radius increases by one. It includes every contribution from pairs and quartets of circular boundaries. The fixed-weight maximum for *every* radius at this cutoff remains a research question. [Insertion identity](WangSorting/FourVolume.lean) · [Derivation and counterexample to comparing individual summands](notes/cutoff-four.md)
- **Cutoff four at radius two.** A separate counting argument proves the fixed-weight maximum for every allowed length. It compares words at distance at most two by the number of circular changes in the center. The proof and small-case checker are included. [Written proof](notes/four-radius-two.md) · [Exact checks](checks/four_radius_two.py)

## Checking the proofs

The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With elan, Git, Python 3 and the Mathlib cache available, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean checks/Axioms.lean > axioms.log
python3 checks/check_axioms.py axioms.log
python3 checks/check_upstream.py
python3 checks/check_all_weights.py
python3 checks/four_boundary.py
python3 checks/four_radius_two.py
```

The axiom audit allows `propext`, `Classical.choice` and `Quot.sound`. The upstream check verifies the Git blob of the bundled upstream statement and compares both counting definitions to that source. Add `--fetch` to repeat the comparison against the upstream server. The cutoff-two enumerator checks every center and every allowed radius through length 16, giving 1,004,886 comparisons. The cutoff-four enumerator checks 31,514 insertion increments through length 14.

## Related public records

- The [separate Lean release for the cutoff eight below the length](https://github.com/gitfalconhub/wang-hamming-n-minus-8/releases/tag/v1.0.0) treats Wang’s original comparison with the constant center. Eight supporting Lean modules from that project are included here at its published revision `878a5f5f2bada8b839cecc214f88b75fd3d3ba3e`.
- [Left to Solve’s Wang page](https://lefttosolve.com/p/mo-491521) tracks the full conjecture. The release here is a partial result. The site also records [another contributor’s constant-center argument at cutoff two](https://lefttosolve.com/api/desk/board?problem=mo-491521&since=1507516) and [the four-run fixed-weight comparison at every even cutoff](https://lefttosolve.com/api/desk/board?problem=mo-491521&since=899944).

Published under **gitfalconhub** with research and formalization assistance from OpenAI Codex and mathematical review and exploration from Gemini workers in Antigravity. Historical priority for the fixed-weight cutoff-two theorem has not been established. The upstream counting definitions retain their [notice and Apache-2.0 license](third_party/left-to-solve/NOTICE).
