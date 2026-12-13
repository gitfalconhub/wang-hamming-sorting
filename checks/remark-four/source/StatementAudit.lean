import FullRemarkFour

/-!
A separate reader's statement of Remark 4. The LHS and RHS quantify over all
candidate words on labeled coordinates. The sorted center is expanded in
the theorem itself. No transfer, polynomial or list appears in the statement.
-/
namespace Wang.StatementAudit

open Finset

theorem fixed_weight_ordinary
    (n k d : ℕ) (y : Fin n → Fin 2) (hk : k ≤ n-1) (hd : 2*d < n) :
    (univ.filter (fun x : Fin n → Fin 2 =>
      (univ.filter (fun i : Fin n =>
        ∃ j : Fin n, j.val = i.val+1 ∧ x i ≠ x j)).card ≤ k ∧
      (univ.filter (fun i : Fin n => x i ≠ y i)).card ≤ d)).card ≤
    (univ.filter (fun x : Fin n → Fin 2 =>
      (univ.filter (fun i : Fin n =>
        ∃ j : Fin n, j.val = i.val+1 ∧ x i ≠ x j)).card ≤ k ∧
      (univ.filter (fun i : Fin n => x i ≠
        (if i.val < (univ.filter (fun j : Fin n => y j = 1)).card
         then (1 : Fin 2) else 0))).card ≤ d)).card := by
  exact Wang.FixedWeight.remark_four n k d y hk hd

theorem sorted_weight {n : ℕ} (y : Fin n → Fin 2) :
    (univ.filter (fun i => WangSorting.sortedCenter y i = 1)).card =
      (univ.filter (fun i => y i = 1)).card := by
  let w := WangSorting.weight y
  have hw : w ≤ n := by
    unfold w WangSorting.weight
    simpa using card_le_univ (s := univ.filter fun i => y i = 1)
  change _ = w
  rw [← Fintype.card_fin w, ← card_univ]
  refine card_bij (fun i hi => (⟨i.val, ?_⟩ : Fin w)) ?_ ?_ ?_
  · simpa [WangSorting.sortedCenter,w] using (mem_filter.mp hi).2
  · intro i hi; exact mem_univ _
  · intro i hi j hj eq
    exact Fin.ext (congrArg (Fin.val : Fin w → ℕ) eq)
  · intro i _
    let j : Fin n := ⟨i.val,lt_of_lt_of_le i.isLt hw⟩
    have hj : j.val < WangSorting.weight y := i.isLt
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,by simp [WangSorting.sortedCenter,hj]⟩,Fin.ext rfl⟩

#print axioms Wang.FixedWeight.even_positive
#print axioms WangSorting.OddJoinInvolution.remark_four_odd
#print axioms Wang.FixedWeight.remark_four
#print axioms fixed_weight_ordinary
#print axioms sorted_weight
end Wang.StatementAudit
