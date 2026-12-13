import WangConstantComparison
import OddJoinInvolution

/-!
Wang’s fixed-weight comparison at every odd cutoff.
Kyle Marieb proved the constant-center inequality in Left to Solve PR 260296.
The local block-reversal theorem identifies the grouped and constant volumes.
Both results are used here in the upstream counting definitions.
-/

namespace WangSorting.OddJoinInvolution

theorem remark_four_odd (n k d : ℕ) (y : Fin n → Fin 2)
    (cutoff : k ≤ n - 1) (proper : 2 * d < n) (odd : k % 2 = 1) :
    OMA.S_mo_491521.volume n k d y ≤
      OMA.S_mo_491521.volume n k d (WangSorting.sortedCenter y) :=
  sorted_comparison_of_original y odd (OMA.solution n k d y cutoff proper)

#print axioms remark_four_odd

end WangSorting.OddJoinInvolution
