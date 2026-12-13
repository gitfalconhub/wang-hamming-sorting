# Wang’s fixed-weight comparison for binary Hamming balls

**Lean-verified proof, 13 December 2026.** Published by the gitfalconhub research project for independent reproduction.

## Result

For any binary word, put all its ones at the beginning and all its zeros at the end. This can only increase or leave unchanged the number of nearby binary words that satisfy a bound on adjacent changes. The distance bound is inclusive and strictly below half the length. Every candidate word is counted on its original labeled positions, regardless of its weight. Changes use only the linear path.

This is [Hailin Wang’s Remark 4](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint). The two centers have exactly the same number of ones. The [source theorem](source/FullRemarkFour.lean) quantifies over natural numbers $n,k,d$, an arbitrary $y:\mathrm{Fin}\ n\to\mathrm{Fin}\ 2$, and the restrictions $k\le n-1$ and $2d<n$. These include $k=0$, $k=n-1$, all constant centers and the largest admissible radius at odd lengths.

- [Ordinary finite sets](source/StatementAudit.lean) state the result with the two sets expanded explicitly. The file also proves that sorting preserves weight.
- [Mathematical proof](Proof.md) presents the argument and explains the variable change in the formalization.
- [Cyclic positivity](source/CyclicSign.lean) proves the sign at all valid ranks for arbitrary lists, including zero lengths. Its statement requires the numeric range, parity and weight conditions only. The base, subset expansion and local recurrences are proved in the dependency files.
- [Original word-count difference](source/OriginalCertificate.lean) relates the first difference to the exact original volumes.
- [Final composition](source/FullRemarkFour.lean) proves the weighted sign for each encoded word, transfers to finite coordinates and joins all cutoff cases.
- [Axiom audit](logs/StatementAudit.log) and [kernel replay](logs/StatementAudit-replay.log) correspond to the expanded statement. See also the [main theorem](logs/FullRemarkFour.log) and its [replay](logs/FullRemarkFour-replay.log).

## Verification and reproduction

The [verification receipt](Verification.md) records the clean build, kernel replays, exact theorem and [all printed axiom reports](Axioms.txt).

The Lean release is pinned in [lean-toolchain](lean-toolchain). The Mathlib revision is [0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). [modules.txt](modules.txt) gives the dependency order for 62 Lean files. [source.sha256](source.sha256) records the source hashes. The prebuilt Mathlib environment is the external dependency. No project object files are required. A local rebuild uses a new object directory separate from the source tree.

Check out the commit containing this package, and enter checks/remark-four. From this directory, run the following with Python 3.9 or newer and a matching Lean and Mathlib installation. Both flags take directory paths.

```sh
python3 -B replay.py --bin /path/to/lean-4.33.1/bin --packages /path/to/.lake/packages
```

The [replay driver](replay.py) verifies the source hashes and builds one module at a time. It checks the axiom reports and invokes leanchecker on the cyclic induction, final theorem and expanded statement. Append `--all-kernels` to repeat the kernel replay for all dependencies. The [CPU guard](limited_lean.py) serializes its direct children and targets an 89% duty cycle on one worker. Run on a POSIX host. The final checks require only **propext**, **Classical.choice** and **Quot.sound**.

The verification receipt distinguishes the standalone replay of this proof from the repository’s broader CI checks. The proof was developed and reviewed with AI assistance. These checks do not establish historical priority or independent peer review.

## Provenance and acknowledgments

The two definitions of jumps and volume are from the [Left to Solve statement credited to @sarrazola](https://github.com/lefttosolve2/open-math-agents/blob/ffb72abdd731d6916cafe00b496f141cddb50081/statements/mo-491521.lean). The source files under WangSorting and WangEight are unchanged dependencies from [gitfalconhub/wang-hamming-sorting at 9231e7c](https://github.com/gitfalconhub/wang-hamming-sorting/tree/9231e7cf6d18290ed20f9b0e661ff262e2192b10). See the [source provenance record](Provenance.md) for hashes and the two adapted imports.

The even-cutoff argument is independent of the constant-center proof. At odd cutoffs the [reversal involution](source/OddJoinInvolution.lean) gives equality for the grouped and constant centers. This uses the original comparison proved by [Kyle Marieb, @mariebks](https://github.com/lefttosolve2/open-math-agents/pull/260296) to finish the odd case. [Rainbows4Blood’s reduction](https://github.com/Rainbows4Blood/open-math-agents/blob/179b5f919b172883df0b635566bbb53c04309f4b/reductions/mo-491521.R1.lean#L21-L27) states an earlier version of this odd equality. See also [hooplajoop’s reflection argument](https://lefttosolve.com/api/desk/board?problem=mo-491521&since=1932067). This implementation uses the original Marieb proof before the [later shortening by @lee-young-jik](https://github.com/lefttosolve2/open-math-agents/pull/269176).

Earlier partial results include [Rainbows4Blood’s report on four circular runs](https://github.com/lefttosolve2/open-math-agents/pull/165898) and [sunidhiashtekar’s board note on two circular intervals](https://lefttosolve.com/api/desk/board?problem=mo-491521&since=1984392). The proof here allows arbitrary run counts. [Marieb’s original board note](https://lefttosolve.com/api/desk/board?problem=mo-491521&since=2392378) distinguishes the all-ones comparison from Remark 4.

The research and Lean development used OpenAI Codex with multiple proof, testing and internal adversarial-review agents. Earlier work on the project included Gemini assistance.

Third-party material is identified in [Provenance.md](Provenance.md), with the [upstream notice](third_party/left-to-solve/NOTICE) and [license](third_party/left-to-solve/LICENSE) retained.
