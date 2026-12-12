import TraceWords
import WordRoot
import WangSorting.CoreCertificateOrbits

/-! Outer induction for the actual cutoff-four volume. Rotation, complement,
radius zero, and the odd midpoint are settled here. The only remaining input
is a signed deletion estimate at the chosen root away from the midpoint. -/
namespace WangSorting.WordInduction

open Finset WangSorting.TraceWords WangSorting.WordRoot WangSorting.LongRun
open WangSorting.RunReduction WangSorting.CoreCertificate
set_option maxHeartbeats 1200000

def sorted (xs : List Bool) :=
  List.replicate (xs.count true) true ++ List.replicate (xs.count false) false

def Increment : Prop :=
  ∀ (u : List Bool) (d : ℕ),
    u.count true ≤ u.count false → 2*d+2 ≤ u.length →
    (∀ z ∈ sites (true :: (u ++ [false])),
      min 0 (1-((u.count false : ℤ)-u.count true)) ≤ z) →
    actual (true :: (u ++ [false])) 4 (d+1) -
      actual (true :: ((sorted u) ++ [false])) 4 (d+1) ≤
    actual u 4 d - actual (sorted u) 4 d

theorem gap_iff (xs : List Bool) (d : ℕ) :
    actual xs 4 d ≤ actual (sorted xs) 4 d ↔ 0 ≤ gap xs 4 d := by
  rw [gap,sub_nonneg]
  rfl

theorem sorted_read (xs : List Bool) (i : Fin (sorted xs).length) :
    asWord (sorted xs) i = if i.val < xs.count true then 1 else 0 := by
  by_cases h : i.val < xs.count true
  · have ht : i.val < (List.replicate (xs.count true) true).length := by simpa using h
    simp [asWord, sorted, List.getElem_append_left ht, h]
  have ht : (List.replicate (xs.count true) true).length ≤ i.val := by
    simpa using Nat.le_of_not_lt h
  simp [asWord, sorted, List.getElem_append_right ht, h]

theorem sorted_jumps (xs : List Bool) :
    WangEight.Original.jumps (asWord (sorted xs)) ≤ 1 := by
  let y := asWord (sorted xs)
  have key (i : Fin (sorted xs).length)
      (hi : ∃ j : Fin (sorted xs).length, j.val = i.val + 1 ∧ y i ≠ y j) :
      i.val + 1 = xs.count true := by
    obtain ⟨j,e,h⟩ := hi
    unfold y at h
    rw [sorted_read,sorted_read] at h
    split_ifs at h <;> omega
  apply card_le_one.mpr
  intro i hi j hj
  have a := key i (mem_filter.mp hi).2
  have b := key j (mem_filter.mp hj).2
  exact Fin.ext (by omega)

theorem at_zero (xs : List Bool) : actual xs 4 0 ≤ actual (sorted xs) 4 0 := by
  have upper : WangEight.Original.volume xs.length 4 0 (asWord xs) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have ex := (mem_filter.mp hx).2.2
    have ey := (mem_filter.mp hy).2.2
    exact (hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero ex)).trans
      (hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero ey)).symm
  have lower : 0 < WangEight.Original.volume (sorted xs).length 4 0 (asWord (sorted xs)) := by
    apply card_pos.mpr
    have hj := sorted_jumps xs
    exact ⟨asWord (sorted xs),mem_filter.mpr ⟨mem_univ _,by omega,by simp⟩⟩
  unfold actual
  omega

theorem sorted_edges (u : List Bool) :
    sorted (true :: (u ++ [false])) = true :: (sorted u ++ [false]) := by
  have wt : (true :: (u ++ [false])).count true = u.count true + 1 := by simp
  have wz : (true :: (u ++ [false])).count false = u.count false + 1 := by simp
  unfold sorted
  rw [wt,wz,List.replicate_succ (a := true),List.replicate_succ' (a := false)]
  simp only [List.cons_append,List.append_assoc]

theorem all_false (xs : List Bool) (hw : xs.count true = 0) : sorted xs = xs := by
  have h := word_length_counts xs
  have e : xs.count false = xs.length := by omega
  unfold sorted
  rw [hw,List.replicate_count_eq_of_count_eq_length e]
  rfl

theorem flipped_counts (xs : List Bool) :
    (xs.map (!·)).count false = xs.count true ∧
    (xs.map (!·)).count true = xs.count false := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases a <;> simp [ih]

/-- The first-minimum root supplies all the hypotheses of the signed
increment estimate for the shorter word. Cyclic permutation preserves
the sorting gap at this even cutoff. -/
theorem minority_step (inc : Increment) (d : ℕ)
    (ih : ∀ u : List Bool, 2*d < u.length → actual u 4 d ≤ actual (sorted u) 4 d)
    (xs : List Bool) (hlen : 2*(d+1)+2 ≤ xs.length)
    (minor : xs.count true ≤ xs.count false) :
    actual xs 4 (d+1) ≤ actual (sorted xs) 4 (d+1) := by
  by_cases ht : xs.count true = 0
  · rw [all_false xs ht]
  obtain ⟨a,b,u,split,rot,floor⟩ := WordRoot.root xs (by omega) minor
    ((xs.count false : ℤ) - xs.count true) rfl
  have count (bit : Bool) : xs.count bit = u.count bit + 1 := by
    have h := congrArg (fun ys : List Bool => ys.count bit) rot
    rw [split]
    cases bit <;> simp at h ⊢ <;> omega
  have mi : u.count true ≤ u.count false := by
    rw [count true, count false] at minor
    omega
  have lu : 2*d+2 ≤ u.length := by
    rw [word_length_counts xs, count true, count false] at hlen
    rw [word_length_counts u]
    omega
  have drift : (xs.count false : ℤ) - xs.count true =
      (u.count false : ℤ) - u.count true := by
    rw [count true,count false]
    omega
  rw [drift] at floor
  have del := inc u d mi lu floor
  have prev := ih u (by omega)
  rw [gap_iff,split,gap_append_comm _ _ _ _ (by decide),rot,← gap_iff,sorted_edges]
  omega

/-- Outer induction for list centers with the single signed increment premise. -/
theorem induction_signed (inc : Increment) (xs : List Bool) (d : ℕ)
    (hp : 2*d < xs.length) : actual xs 4 d ≤ actual (sorted xs) 4 d := by
  induction d generalizing xs with
  | zero => exact at_zero xs
  | succ d ih =>
    by_cases mid : xs.length = 2*(d+1)+1
    · rw [gap_iff,midpoint_gap _ _ _ mid]
    have len : 2*(d+1)+2 ≤ xs.length := by omega
    by_cases h : xs.count true ≤ xs.count false
    · exact minority_step inc d ih xs len h
    have counts := flipped_counts xs
    have p := minority_step inc d ih (xs.map (!·)) (by simpa using len) (by omega)
    rw [gap_iff, gap_flip] at p
    exact (gap_iff xs _).mpr p

/-- The corresponding finite-coordinate statement for Wang's ordinary
volume follows from the public list-to-word transport. -/
theorem cutoff_four (inc : Increment) {n d : ℕ} (hp : 2*d < n)
    (y : WangEight.Words.Word n) :
    WangEight.Original.volume n 4 d y ≤
      WangEight.Original.volume n 4 d (sortedCenter y) := by
  apply sorted_volume_of_list y
  intro xs hx
  have h := induction_signed inc xs d (by omega)
  unfold actual sorted at h
  unfold sortedWord
  exact_mod_cast h

end WangSorting.WordInduction
