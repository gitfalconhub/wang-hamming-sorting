import WangSorting.FlipDefs

namespace WangSorting.Flips

open Finset WangEight.Words

private theorem flipped_ne (x : Fin 2) : 1-x ≠ x := by fin_cases x <;> decide
private theorem flip_of_ne (x y : Fin 2) (h : x ≠ y) : 1-x = y := by
  fin_cases x <;> fin_cases y <;> first | rfl | contradiction

/-- Every candidate word has exactly one set of mismatches with a fixed center. -/
def errorsEquiv {n : Nat} (y : Word n) : Word n ≃ Finset (Fin n) where
  toFun x := univ.filter (fun i => x i ≠ y i)
  invFun s := flip y s
  left_inv x := by
    funext i
    by_cases h : x i = y i
    · simp [flip,h]
    · simp [flip,h,flip_of_ne _ _ (Ne.symm h)]
  right_inv s := by
    ext i
    by_cases hi : i ∈ s <;> simp [flip,hi,flipped_ne]

theorem hamming_flip {n : Nat} (y : Word n) (s : Finset (Fin n)) :
    hammingDist (flip y s) y = s.card := by
  exact congrArg Finset.card ((errorsEquiv y).right_inv s)

theorem marks_flip {n : Nat} [NeZero n] (y : Word n) (s : Finset (Fin n)) :
    marks (flip y s) = ((marks y) \ (edgeBoundary s)) ∪ (edgeBoundary s \ marks y) := by
  apply Finset.ext
  intro i
  have hm (x : Word n) : i ∈ marks x ↔ x i ≠ x (i+1) := by simp [marks]
  have hb : i ∈ edgeBoundary s ↔ ¬ (i ∈ s ↔ i+1 ∈ s) := by simp [edgeBoundary]
  simp only [mem_union,mem_sdiff,hm,hb,flip]
  by_cases hi : i ∈ s <;> by_cases hj : i+1 ∈ s <;> simp [hi,hj] <;>
    generalize y i = a <;> generalize y (i+1) = c <;> fin_cases a <;> fin_cases c <;> decide

/-- Conservation of the cut count plus twice the intersection of the two cut sets. -/
theorem flip_variation {n : Nat} [NeZero n] (y : Word n) (s : Finset (Fin n)) :
    (marks (flip y s)).card + 2 * (marks y ∩ edgeBoundary s).card =
      (marks y).card + (edgeBoundary s).card := by
  rw [marks_flip,card_union_of_disjoint (by exact disjoint_sdiff_self_left.mono_right sdiff_subset)]
  have h := card_sdiff_add_card_inter (marks y) (edgeBoundary s)
  have h' := card_sdiff_add_card_inter (edgeBoundary s) (marks y)
  rw [inter_comm] at h'
  omega

theorem marks_even {n : Nat} [NeZero n] (y : Word n) : (marks y).card % 2 = 0 := by
  have bit (a b : Fin 2) : (if a ≠ b then (1 : ZMod 2) else 0) = (b.val : ZMod 2) - a.val := by
    fin_cases a <;> fin_cases b <;> decide
  have parity : ((marks y).card : ZMod 2) = 0 := by
    rw [marks,card_filter]
    push_cast
    simp_rw [bit]
    rw [sum_sub_distrib]
    have hs : (∑ i : Fin n, ((y (i+1)).val : ZMod 2)) = ∑ i : Fin n, ((y i).val : ZMod 2) :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i => ((y i).val : ZMod 2))
    rw [hs,sub_self]
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp parity)

/-- A linear cutoff of even parity gives the same test after adding the seam. -/
theorem marks_cutoff {n : Nat} [NeZero n] (y : Word n) (k : Nat) (hk : k%2=0) :
    WangEight.Original.jumps y ≤ k ↔ (marks y).card ≤ k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hc : (marks y).card = WangEight.Original.jumps y +
      (if y (Fin.last n) ≠ y (Fin.last n + 1) then 1 else 0) := by
    rw [marks,card_filter,Fin.sum_univ_castSucc,← WangEight.Original.jumps_eq]
    simp [jumps,Finset.card_filter,Fin.coeSucc_eq_succ]
  have hm := marks_even y
  split_ifs at hc <;> omega

/-- Exact volume as accepted error masks, valid for every even cutoff. -/
theorem volume_even {n : Nat} [NeZero n] (y : Word n) (k d : Nat) (hk : k%2=0) :
    WangEight.Original.volume n k d y =
      (univ.filter (fun s : Finset (Fin n) => s.card ≤ d ∧ admitted (marks y) k s)).card := by
  unfold WangEight.Original.volume
  apply card_equiv (errorsEquiv y)
  intro x
  simp only [mem_filter,mem_univ,true_and]
  let s := (errorsEquiv y) x
  have hdist : hammingDist x y = s.card := rfl
  have hvar := flip_variation y s
  have hflip : flip y s = x := (errorsEquiv y).left_inv _
  rw [hflip] at hvar
  change _ ↔ s.card ≤ d ∧ admitted (marks y) k s
  rw [marks_cutoff x k hk,hdist]
  unfold admitted
  omega

/-- Exact separation into empty, singleton and two-vertex flip configurations. -/
theorem volume_four_two {n : Nat} [NeZero n] (y : Word n) :
    WangEight.Original.volume n 4 2 y =
      ((univ.powersetCard 0).filter (admitted (marks y) 4)).card +
      ((univ.powersetCard 1).filter (admitted (marks y) 4)).card +
      ((univ.powersetCard 2).filter (admitted (marks y) 4)).card := by
  rw [volume_even _ _ _ (by decide)]
  let D (j : Nat) := (univ.powersetCard j).filter (admitted (marks y) 4)
  have hd (s : Finset (Fin n)) (j : Nat) :
      s ∈ D j ↔ s.card = j ∧ admitted (marks y) 4 s := by simp [D]
  have split : univ.filter (fun s : Finset (Fin n) => s.card ≤ 2 ∧ admitted (marks y) 4 s) =
      (D 0 ∪ D 1) ∪ D 2 := by
    ext s
    simp only [mem_union,hd,mem_filter,mem_univ,true_and]
    by_cases h : admitted (marks y) 4 s <;> simp [h]
    rw [← card_eq_zero]; omega
  have dj {j k} (h : j ≠ k) : Disjoint (D j) (D k) := by
    rw [disjoint_left]; intro s hs ht
    exact h (((hd s j).mp hs).1.symm.trans ((hd s k).mp ht).1)
  rw [split, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dj (by decide),dj (by decide)⟩),
    card_union_of_disjoint (dj (by decide))]

end WangSorting.Flips
