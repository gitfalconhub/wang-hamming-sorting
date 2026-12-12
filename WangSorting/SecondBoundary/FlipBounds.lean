import WangEight.Original

namespace WangSorting.SecondBoundary.FlipBounds

open Finset WangEight.Original

private theorem other_ne (a : Fin 2) : 1-a ≠ a := by fin_cases a <;> decide
private theorem eq_other (a b : Fin 2) (h : a ≠ b) : a = 1-b := by
  fin_cases a <;> fin_cases b <;> first | rfl | contradiction

def flipAt {n : ℕ} (x : Fin n → Fin 2) (i j : Fin n) : Fin 2 :=
  if j = i then 1 - x j else x j

private def edgeStarts {n : ℕ} (x : Fin n → Fin 2) :=
  univ.filter fun i => ∃ j : Fin n, j.val = i.val+1 ∧ x i ≠ x j

/-- Flipping one bit creates at most two original linear changes, including at endpoints. -/
theorem jumps_flipAt_le {n : ℕ} (x : Fin n → Fin 2) (i : Fin n) :
    jumps (flipAt x i) ≤ jumps x + 2 := by
  let prev := univ.filter fun j : Fin n => j.val+1 = i.val
  have hone : prev.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    exact Fin.ext (by omega)
  have hsub : edgeStarts (flipAt x i) ⊆ edgeStarts x ∪ (insert i prev) := by
    intro a ha
    obtain ⟨b, hb, diff⟩ := (mem_filter.mp ha).2
    by_cases h : a = i
    · exact mem_union_right _ (mem_insert.mpr (Or.inl h))
    by_cases h' : b = i
    · exact mem_union_right _ (mem_insert.mpr (Or.inr (mem_filter.mpr
        ⟨mem_univ _, by simpa [h'] using hb.symm⟩)))
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_univ _, b, hb, by simpa [flipAt,h,h'] using diff⟩)
  change (edgeStarts (flipAt x i)).card ≤ (edgeStarts x).card+2
  have h₁ := card_le_card hsub
  have h₂ := card_union_le (edgeStarts x) (insert i prev)
  have h₃ := card_insert_le i prev
  omega

/-- On an agreeing coordinate the same flip gains exactly one mismatch. -/
theorem distance_flipAt_agree {n : ℕ} (x B : Fin n → Fin 2) (i : Fin n) (hi : x i = B i) :
    hammingDist (flipAt x i) B = hammingDist x B+1 := by
  let errors := univ.filter fun j : Fin n => x j ≠ B j
  have hnew : (univ.filter fun j : Fin n => flipAt x i j ≠ B j) = insert i errors := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,errors]
    by_cases h : j = i
    · subst j
      simp [flipAt,hi,other_ne]
    · simp [flipAt,h]
  have absent : i ∉ errors := by simp [errors,hi]
  change (univ.filter fun j : Fin n => flipAt x i j ≠ B j).card = errors.card+1
  rw [hnew,card_insert_of_notMem absent]

/-- Two spare jumps let a maximizing prefix flip every remaining agreement.
The argument works for a cutoff of either parity. -/
theorem farthest_eq_complement_of_two_spare {n k : ℕ} (B x : Fin n → Fin 2)
    (low : jumps x+2 ≤ k)
    (maximal : ∀ z : Fin n → Fin 2, jumps z ≤ k → hammingDist z B ≤ hammingDist x B) :
    x = fun i => 1-B i := by
  funext i
  apply eq_other
  intro hi
  have hj := jumps_flipAt_le x i
  have hm := maximal (flipAt x i) (by omega)
  rw [distance_flipAt_agree x B i hi] at hm
  omega

/-- If the center has at least k−1 jumps, every maximizing prefix has at
least k−1 jumps. -/
theorem farthest_at_least_cutoff_pred {n k : ℕ} (B x : Fin n → Fin 2)
    (many : k-1 ≤ jumps B)
    (maximal : ∀ z : Fin n → Fin 2, jumps z ≤ k → hammingDist z B ≤ hammingDist x B) :
    k-1 ≤ jumps x := by
  by_contra! low
  have heq := farthest_eq_complement_of_two_spare B x (by omega) maximal
  have hcomp : jumps (fun i => 1-B i) = jumps B := by simp [jumps]
  rw [heq,hcomp] at low
  omega

/-- At a cutoff-four maximizer with at most two changes every site is the opposite bit. -/
theorem farthest_low_eq_complement {n : ℕ} (B x : Fin n → Fin 2) (low : jumps x ≤ 2)
    (maximal : ∀ z : Fin n → Fin 2, jumps z ≤ 4 → hammingDist z B ≤ hammingDist x B) :
    x = fun i => 1-B i :=
  farthest_eq_complement_of_two_spare B x (by omega) maximal

/-- For a prefix with at least three changes, every cutoff-four farthest candidate
uses at least three changes. This includes the requested four-change prefix case. -/
theorem farthest_has_three_jumps {n : ℕ} (B x : Fin n → Fin 2) (many : 3 ≤ jumps B)
    (maximal : ∀ z : Fin n → Fin 2, jumps z ≤ 4 → hammingDist z B ≤ hammingDist x B) :
    3 ≤ jumps x := farthest_at_least_cutoff_pred (k := 4) B x many maximal

end WangSorting.SecondBoundary.FlipBounds
