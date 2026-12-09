import WangEight.Normalization
import WangSorting.FlipDefs
import WangSorting.Theorem

namespace WangSorting.Rotations
open Finset WangEight.Words WangEight.Normalization WangSorting.Flips

private theorem jumps_ok {n} (x : Word (n+1)) : jumps x ≤ 4 ↔ circular x ≤ 4 := by
  have he := circular_is_even x
  have hj := circular_eq_jumps x
  split at hj <;> omega

theorem rotate_volume_four {n} (r : Fin (n+1)) (y : Word (n+1)) (d : Nat) :
    WangEight.Original.volume (n+1) 4 d (rotate r y) = WangEight.Original.volume (n+1) 4 d y := by
  rw [← WangEight.Original.volume_eq, ← WangEight.Original.volume_eq]
  symm
  apply Finset.card_equiv (rotateEquiv r)
  intro x
  simp only [mem_filter,mem_univ,true_and]
  change _ ↔ jumps (rotate r x) ≤ 4 ∧ hammingDist (rotate r x) (rotate r y) ≤ d
  rw [jumps_ok, jumps_ok (rotate r x), rotate_circular, rotate_dist]

private def rises {n} (x : Word (n+1)) : Finset (Fin (n+1)) :=
  univ.filter (fun i => x i = 0 ∧ x (i+1) = 1)

private theorem marks_rises {n} (x : Word (n+1)) :
    (marks x).card = 2 * (rises x).card := by
  let bit := fun i : Fin (n+1) => ((x i).val : ℤ)
  have next : ∑ i, bit (i+1) = ∑ i, bit i := Equiv.sum_comp (Equiv.addRight (1 : Fin (n+1))) bit
  have loc (a b : Fin 2) :
      (if a ≠ b then (1:ℤ) else 0) =
        2*(if a=0 ∧ b=1 then 1 else 0) - ((b.val:ℤ)-a.val) := by
    fin_cases a <;> fin_cases b <;> decide
  have eq : ((marks x).card : ℤ) =
      2 * ∑ i : Fin (n+1), if x i=0 ∧ x (i+1)=1 then (1:ℤ) else 0 := by
    rw [marks,card_filter]
    push_cast
    simp_rw [loc]
    simp only [sum_sub_distrib, ← mul_sum]
    change _ - (∑ i, bit (i+1) - ∑ i, bit i) = _
    rw [next]; ring
  have hs : (rises x).card = ∑ i : Fin (n+1), if x i=0 ∧ x (i+1)=1 then 1 else 0 := Finset.card_filter _ _
  rw [hs]
  exact_mod_cast eq

private theorem sorted_of_antitone {n} (y : Word n) (hy : Antitone y) : y = sortedCenter y := by
  funext i
  by_cases hi : y i = 1
  · have hsub : Finset.Iic i ⊆ univ.filter (fun j => y j = 1) := by
      intro j hj
      have h := hy (Finset.mem_Iic.mp hj)
      apply mem_filter.mpr
      exact ⟨mem_univ _,by omega⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    simp [sortedCenter,weight,hi,show i.val < _ from this]
  · have hsub : univ.filter (fun j => y j = 1) ⊆ Finset.Iio i := by
      intro j hj
      have hj := (mem_filter.mp hj).2
      apply Finset.mem_Iio.mpr
      by_contra! h
      have hh := hy h
      omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    have hn : ¬ i.val < weight y := Nat.not_lt.mpr this
    rw [sortedCenter, if_neg hn]
    omega

private theorem cast_next {n} (i : Fin n) : i.castSucc + 1 = i.succ := by
  apply Fin.ext; rw [Fin.val_add_one_of_lt (by simp)]; rfl

private theorem rotate_weight {n} (r : Fin (n+1)) (y : Word (n+1)) :
    weight (rotate r y) = weight y := by
  apply Finset.card_equiv (Equiv.addRight r)
  intro i
  change (i ∈ univ.filter (fun j => y (j+r) = 1)) ↔ _
  simp

/-- A circular center with at most two changes is already sorted up to rotation. -/
theorem few_changes {n : Nat} [NeZero n] (y : Word n) (d : Nat) (hm : (marks y).card ≤ 2) :
    WangEight.Original.volume n 4 d y = WangEight.Original.volume n 4 d (sortedCenter y) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    have hc := marks_rises y
    have hcard : (rises y).card ≤ 1 := by omega
    have one : ∀ i ∈ rises y, ∀ j ∈ rises y, i=j := Finset.card_le_one.mp hcard
    by_cases hr : (rises y).Nonempty
    · obtain ⟨j,hj⟩ := hr
      let r := j+1
      have hy : Antitone (rotate r y) := by
        apply Fin.antitone_iff_succ_le.mpr
        intro i
        by_contra! h
        change y (i.castSucc + r) < y (i.succ + r) at h
        have hj' : i.castSucc+r ∈ rises y := by
          simp only [rises,mem_filter,mem_univ,true_and]
          rw [show i.castSucc+r+1 = i.succ+r by rw [add_right_comm,cast_next]]
          omega
        have he := one _ hj' _ hj
        have hlast : (Fin.last n : Fin (n+1)) + 1 = 0 := by apply Fin.ext; simp
        have eq : i.castSucc + r = Fin.last n + r := by
          rw [he]; dsimp [r]; rw [add_left_comm, hlast, add_zero]
        exact (Fin.castSucc_ne_last i) (add_right_cancel eq)
      have he := sorted_of_antitone _ hy
      have hs : sortedCenter (rotate r y) = sortedCenter y := by
        funext i; simp [sortedCenter,rotate_weight]
      rw [← rotate_volume_four r y d, he.trans hs]
    · have hy : Antitone y := by
        apply Fin.antitone_iff_succ_le.mpr
        intro i
        by_contra! h
        apply hr
        refine ⟨i.castSucc,?_⟩
        simp only [rises,mem_filter,mem_univ,true_and,cast_next]
        omega
      rw [← sorted_of_antitone _ hy]
end WangSorting.Rotations
