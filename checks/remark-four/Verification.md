# Verification receipt

13 December 2026 · Standalone verification · gitfalconhub research project

**Result.** The clean build succeeded for all 62 Lean source modules in the [dependency list](modules.txt). The kernel replay succeeded for the [full cyclic induction](logs/CyclicSign-replay.log), [combined theorem](logs/FullRemarkFour-replay.log), and [independently expanded statement](logs/StatementAudit-replay.log).

## Checked statements

[Wang.FixedWeight.remark_four](source/FullRemarkFour.lean) asserts, in the original definitions,

```lean
theorem remark_four (n k d : ℕ) (y : Fin n → Fin 2)
    (cutoff : k ≤ n - 1) (proper : 2 * d < n) :
    OMA.S_mo_491521.volume n k d y ≤
      OMA.S_mo_491521.volume n k d (WangSorting.sortedCenter y)
```

[Wang.StatementAudit.fixed_weight_ordinary](source/StatementAudit.lean) expands both sides into ordinary finite sets with no project helpers in the type. The second theorem in the same file checks the number of ones after sorting. No assumption about the number, separation, or lengths of runs occurs in either version of the comparison.

The [audit log](logs/StatementAudit.log) gives exactly the following dependencies for each of the even, odd, full, expanded and weight-preservation statements.

```text
[propext, Classical.choice, Quot.sound]
```

The [complete output index](Axioms.txt) contains 204 reports covering 201 distinct declarations. All reports use subsets of the three axioms above. No placeholder axioms appear. All source files passed the additional text check for placeholders, new axioms, unsafe declarations and native decision tactics. All 23 copied project dependencies matched the pinned public sources. The two upstream adaptations were checked independently against their recorded originals. See [provenance](Provenance.md).

## Environment

| Check | Observation |
|---|---|
| Lean | 4.33.1 release, arm64-apple-darwin24.6.0, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 |
| Mathlib | 0df444a360eaa60ab8c11dca51a86af692955474 |
| Project inputs | Isolated source directory with 62 Lean files, no existing project object files in the build directory or import path |
| Compiler | One worker, warnings treated as errors |
| Dependencies reused | Pinned Mathlib, its packages and the Lean toolchain |
| SHA-256 of source.sha256 | `e85ec4e53927211f3afa00e0a2f719e74aadf97ff23b05c5aaee741c33e0c419` |
| SHA-256 of Axioms.txt | `edea8841b14ac4f6fbd6364e14a5eb8774c17eb3a803454ee1a4e4464cff2e5d` |

The compiler was run directly through the single-worker guard, in the same order used by [replay.py](replay.py). The first invocation of the isolated kernel checker could not locate the Lean executable. Setting PATH to include the pinned toolchain resolved this. The three isolated kernel checks then exited successfully without source changes. The replay driver includes the PATH setting. Its source and axiom validation functions were tested against this build. Its optional all-dependencies kernel replay was not run.

These checks were performed locally. Public availability does not imply external peer review, official acceptance, or a platform award.
