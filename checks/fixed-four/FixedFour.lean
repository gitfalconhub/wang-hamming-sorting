import HeightValue
import SiteWord
import WordInduction

/-! Wang's fixed-weight grouping inequality, Remark 4, cutoff four.
All coordinates are labeled. The comparison uses the original linear jump
count and all natural radii satisfying 2*d < n. -/
namespace WangSorting.FixedFour

open WangSorting WangSorting.TraceWords WangSorting.WordRoot
open WangSorting.WordInduction WangSorting.Selections
open WangSorting.RunReduction WangSorting.CoreCertificate
set_option maxHeartbeats 2400000

theorem increment : Increment := by
  intro u d minor hl lo
  let m := (u.length : ℤ) - 2*d - 1
  let c := (u.count true : ℤ) - 1 - d
  let Q := (u.count false : ℤ) - u.count true
  have hm : 1 ≤ m := by unfold m; omega
  have hQ : 0 ≤ Q := by unfold Q; omega
  have he : m = Q+2*c+1 := by
    have := word_length_counts u
    unfold m Q c
    omega
  obtain ⟨H,h0,rise,hz,bound⟩ := SiteWord.realize u (min 0 (1-Q)) lo
  have sign := SiteColumns.all_increments H h0 rise m c Q hm hQ he
    (u.count true+1) bound
  have ins := HeightValue.insert m c u H (u.count true) hz
  have ord := HeightValue.insert m c (sorted u) (fun i => (i:ℤ)) (u.count true)
    (SiteWord.sorted (u.count true) (u.count false))
  have hlen : u.length = (sorted u).length := by
    simp only [sorted,List.length_append,List.length_replicate]
    have := word_length_counts u
    omega
  have hw : u.count true = (sorted u).count true := (count_sorted_true u).symm
  have lg : (true :: (u ++ [false])).length =
      (true :: (sorted u ++ [false])).length := by simp [hlen]
  have wg : (true :: (u ++ [false])).count true =
      (true :: (sorted u ++ [false])).count true := by simp [hw]
  have em : m = ((true :: (u ++ [false])).length : ℤ) - 2*(d+1:ℕ)-1 := by
    simp only [List.length_cons,List.length_append,List.length_nil]
    unfold m
    omega
  have ec : c = ((true :: (u ++ [false])).count true : ℤ)-1-(d+1:ℕ) := by
    unfold c
    simp
    omega
  rw [GradeValue.gap _ _ (by simp) lg wg (d+1) m c em ec,
      GradeValue.gap _ _ (by omega) hlen hw d m c rfl rfl]
  omega

theorem lists (xs : List Bool) (d : ℕ) (hp : 2*d < xs.length) :
    actual xs 4 d ≤ actual (sorted xs) 4 d :=
  induction_signed increment xs d hp

theorem cutoff_four {n d : ℕ} (hp : 2*d < n) (y : WangEight.Words.Word n) :
    WangEight.Original.volume n 4 d y ≤
      WangEight.Original.volume n 4 d (sortedCenter y) :=
  WordInduction.cutoff_four increment hp y

end WangSorting.FixedFour
