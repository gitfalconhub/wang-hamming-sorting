import WangSorting.SecondBoundary.FlipBounds
import WangSorting.SecondBoundary.LowerClassification

namespace WangSorting.SecondBoundary.HeightReduction

open Finset WangEight.Words _root_.WangSorting.SecondBoundary.FlipBounds _root_.WangSorting.SecondBoundary.LowerClassification

private theorem two_bits {u v : Fin 2} (ne : u ≠ v) : 1-u=v := by
  fin_cases u <;> fin_cases v <;> first | rfl | contradiction

/-- Every three-change prefix can gain one mismatch by flipping a matching
endpoint when the center has equal endpoints. That flip changes endpoint parity,
so the usual five-change upper bound improves to four. -/
theorem rank_three_improves {a} (B p : Word (a+1)) (ends : B (Fin.last a)=B 0)
    (rank : jumps p=3) :
    ∃ z : Word (a+1), jumps z ≤ 4 ∧ hammingDist z B = hammingDist p B+1 := by
  have par := WangEight.Normalization.circular_is_even p
  rw [WangEight.Normalization.circular_eq_jumps,rank] at par
  have diff : p (Fin.last a) ≠ p 0 := by intro eq; simp [eq] at par
  have idx : Fin.last a ≠ (0 : Fin (a+1)) := fun h => diff (congrArg p h)
  have flip (i : Fin (a+1)) (agree : p i=B i)
      (same : flipAt p i (Fin.last a)=flipAt p i 0) :
      ∃ z : Word (a+1), jumps z ≤ 4 ∧ hammingDist z B = hammingDist p B+1 := by
    have upper := jumps_flipAt_le p i
    rw [←WangEight.Original.jumps_eq,←WangEight.Original.jumps_eq,rank] at upper
    have even := WangEight.Normalization.circular_is_even (flipAt p i)
    rw [WangEight.Normalization.circular_eq_jumps] at even
    simp [same] at even
    exact ⟨flipAt p i,by omega,distance_flipAt_agree p B i agree⟩
  by_cases first : p 0=B 0
  · apply flip 0 first
    simpa [flipAt,idx] using (two_bits diff.symm).symm
  · have last : p (Fin.last a)=B (Fin.last a) := by
      rw [ends,←two_bits first,←two_bits diff.symm]
    apply flip (Fin.last a) last
    simpa [flipAt,idx.symm] using two_bits diff

theorem low_rank_margin {a} (B : Word (a+1)) (d : ℕ) (ends : B (Fin.last a)=B 0)
    (many : 3≤jumps B) (upper : ∀ z, jumps z≤4 → hammingDist z B ≤ d+2)
    (p : Word (a+1)) (low : jumps p≤3) : hammingDist p B ≤ d+1 := by
  by_contra! bad
  by_cases three : jumps p=3
  · obtain ⟨z,j,h⟩ := rank_three_improves B p ends three
    have := upper z j
    omega
  · have maxWord : ∀ z, WangEight.Original.jumps z ≤ 4 → hammingDist z B ≤ hammingDist p B := by
      intro z j; rw [←WangEight.Original.jumps_eq] at j
      have := upper z j; omega
    have mj : 3≤WangEight.Original.jumps B := by rwa [←WangEight.Original.jumps_eq]
    have := farthest_has_three_jumps B p mj maxWord
    rw [←WangEight.Original.jumps_eq] at this
    omega

/-- Any zero-constant prefix is at least two mismatches below an upper bound
once the core has two different zero sites, because both can be flipped within
the total budget four. -/
theorem zero_margin {a} (B : Word (a+1)) (d : ℕ) (i j : Fin (a+1)) (ij : i≠j)
    (bi : B i=0) (bj : B j=0) (upper : ∀ z, jumps z≤4 → hammingDist z B ≤ d+2)
    (p : Word (a+1)) (flat : jumps p=0) (head : p 0=0) : hammingDist p B ≤ d := by
  have neighbor : ∀ k : Fin a, p k.castSucc=p k.succ := by
    simpa [jumps,card_eq_zero,filter_eq_empty_iff] using flat
  have allzero (k : Fin (a+1)) : p k=0 := by
    induction k using Fin.induction with
    | zero => exact head
    | succ k ih => exact (neighbor k).symm.trans ih
  have pi : p i=B i := (allzero _).trans bi.symm
  have pj : flipAt p i j=B j := by simp [flipAt,ij.symm,allzero,bj]
  have first := jumps_flipAt_le p i
  have second := jumps_flipAt_le (flipAt p i) j
  simp only [←WangEight.Original.jumps_eq] at first second
  have H := upper (flipAt (flipAt p i) j) (by omega)
  rw [distance_flipAt_agree _ _ _ pj,distance_flipAt_agree _ _ _ pi] at H
  omega

end WangSorting.SecondBoundary.HeightReduction
