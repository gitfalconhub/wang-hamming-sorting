# Source provenance for the local verification

This is a review package for the gitfalconhub research project. Its source tree is the transitive import set for [StatementAudit](source/StatementAudit.lean), excluding Mathlib, Lean and their packaged dependencies. The source inventory contains 62 files and 7,673 lines. [Each file is hashed](source.sha256).

## Existing sorting project

The 23 files under [WangSorting](source/WangSorting) and [WangEight](source/WangEight) were copied byte for byte from [9231e7cf6d18290ed20f9b0e661ff262e2192b10](https://github.com/gitfalconhub/wang-hamming-sorting/tree/9231e7cf6d18290ed20f9b0e661ff262e2192b10). In particular [TraceBridge](source/WangSorting/TraceBridge.lean) supplies the exact polynomial enumeration, and [Theorem](source/WangSorting/Theorem.lean) transfers the comparison from lists to labeled coordinates. The public definitions in [Original](source/WangEight/Original.lean) reproduce the @sarrazola statement. The SHA-256 comparison was performed on the isolated source tree, separately from the axiom check.

## Adapted upstream material

The [notice](third_party/left-to-solve/NOTICE) and [Apache 2.0 license](third_party/left-to-solve/LICENSE) are retained. The following files are local adaptations. These changes were checked by reconstructing both files from the recorded originals and comparing the resulting bytes.

| Source | Original SHA-256 | Local SHA-256 |
|---|---|---|
| [@sarrazola statement](https://github.com/gitfalconhub/wang-hamming-sorting/blob/9231e7cf6d18290ed20f9b0e661ff262e2192b10/third_party/left-to-solve/mo-491521.source.txt) | `bd96dd280103c459717e8eadec158db61ea0e77ff2fccea603e467c567810124` | `8a8921e6e1f5757a73064d4797a96aff3977eb8a49258a2f6c23f502dbbb2852` |
| [@mariebks proof at d1fde06](https://github.com/mariebks/open-math-agents/blob/d1fde06c16c7f7d4d2943f6031992791b314a8cf/proofs/mo-491521.lean) | `2b5bbcae009e1f134a34d28a6db2cf8de50eb9699f2d0c695ef4430e1acb58dd` | `f96188ea216cfaae0aff6024ad610c461cccdb61dc26c90e3bb826a5a2ff326f` |

1. [S_mo_491521](source/OMAStatements/S_mo_491521.lean) retains the problem header and the original definitions of jumps and volume. The unfinished benchmark theorem was omitted. A comment marks the change.
2. [WangConstantComparison](source/WangConstantComparison.lean) retains Kyle Marieb’s mathematical proof. A header comment marks the adaptation. The last wrapper formerly obtained its type by referring to the benchmark declaration. The local wrapper writes that type explicitly, qualifying the volume name, and requests the axiom report for OMA.solution. The [resulting axiom report](logs/WangConstantComparison.log) can be inspected independently.

## Local proof development

The other 37 modules draw on the local gitfalconhub sorting project, including the previously checked odd-cutoff adapter and block reversal. The method for the even cutoffs uses the exact trace quotient and the induction over consecutive flagged slots. [Proof.md](Proof.md) describes the mathematics. Earlier statements of the odd symmetry and the separate original comparison are credited in the [readme](README.md). The attribution applies to the mathematical components. No claim of historical priority follows from successful formalization.

The independent check of the final statement uses the direct finite-set definition with no calls to the project's volume or sorted-center helpers in its type. The Lean kernel accepts the proof by definitional equality. The cardinality check for the sorted center is separate. No claim of public review, journal acceptance, platform credit or prize eligibility is made.
