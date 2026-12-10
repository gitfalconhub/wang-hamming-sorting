import WangSorting.SharpCore

namespace WangSorting.RunReduction

open WangSorting.RunProfiles WangSorting.LongRun

/-- In the first run strip, only doubling a singleton among peers of
length at most two has to be supplied. The sharp cap handles larger lengths,
and complement pairing supplies the initial odd-midpoint value. -/
theorem first_strip_of_binary_singleton_growth (p : ℕ)
    (growth : ∀ left right : List ℕ, left.length + 1 + right.length = 2 * p →
      (∀ l ∈ left ++ right, 0 < l ∧ l ≤ 2) →
      2 * (p + 1) < (left ++ 1 :: right).sum →
      gap (word true (left ++ 1 :: right)) 4 (p + 1) ≤
        gap (word true (left ++ 2 :: right)) 4 (p + 1))
    (ls : List ℕ) (hlen : ls.length = 2 * p) (positive : ∀ l ∈ ls, 0 < l)
    (proper : 2 * (p + 1) < ls.sum) : 0 ≤ gap (word true ls) 4 (p + 1) := by
  refine reduce_to_capped_profiles true (p + 1) 2 (2 * p) (by decide) ?_ ?_ ls hlen positive proper
  · intro left right L count hl hr cap interior
    apply extend_sharp_profile left right L (p + 1) (by omega) hl hr _ interior
    rw [count, show (2 * p) / 2 = p by omega, show p + 1 + 1 - p = 2 by omega]
    simpa using cap
  · intro binary count cap interior
    generalize total_eq : binary.sum = total at interior
    induction total using Nat.strong_induction_on generalizing binary with
    | h total ih =>
      by_cases midpoint : total = 2 * (p + 1) + 1
      · rw [midpoint_gap (word true binary) 4 (p + 1) (by rw [word_length, total_eq, midpoint])]
      have hasTwo : 2 ∈ binary := by
        by_contra none
        have allOne : ∀ l ∈ binary, l = 1 := by
          intro l hl
          have := cap l hl
          have notTwo : l ≠ 2 := fun eq => none (eq ▸ hl)
          omega
        rw [List.eq_replicate_length.mpr allOne, List.sum_replicate, smul_eq_mul,
          mul_one, count] at total_eq
        omega
      obtain ⟨left, right, rfl⟩ := List.append_of_mem hasTwo
      have count' : left.length + 1 + right.length = 2 * p := by
        simp only [List.length_append, List.length_cons] at count
        omega
      have peer_bounds : ∀ l ∈ left ++ right, 0 < l ∧ l ≤ 2 := by
        intro l hl
        have included : l ∈ left ++ 2 :: right := by
          rcases List.mem_append.mp hl with inLeft | inRight
          · exact List.mem_append_left _ inLeft
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ inRight)
        exact cap l included
      let smaller := left ++ 1 :: right
      have smallerSum : smaller.sum + 1 = total := by
        simp [smaller, List.sum_append] at total_eq ⊢
        omega
      have smallerCap : ∀ l ∈ smaller, 0 < l ∧ l ≤ 2 := by
        intro l hl
        simp only [smaller, List.mem_append, List.mem_cons] at hl
        rcases hl with inLeft | rfl | inRight
        · exact peer_bounds l (List.mem_append_left _ inLeft)
        · decide
        · exact peer_bounds l (List.mem_append_right _ inRight)
      have smallerProper : 2 * (p + 1) < smaller.sum := by omega
      have nonnegative : 0 ≤ gap (word true smaller) 4 (p + 1) := by
        exact ih smaller.sum (by omega) smaller (by simpa [smaller] using count)
          smallerCap rfl smallerProper
      exact nonnegative.trans (growth left right count' peer_bounds smallerProper)

end WangSorting.RunReduction
