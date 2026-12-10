import Mathlib.Tactic

namespace WangSorting.GroupedFirstStrip

open Finset

/-- A lower bound for all terms in each group is a lower bound for the
whole sum. Terms in a group may share the same uncertain integer argument. -/
theorem lower_bound_of_group_bounds {α β : Type*} [DecidableEq β]
    (terms : Finset α) (key : α → β) (values : α → ℕ → ℤ)
    (argument lower : β → ℕ) (bound : β → ℤ)
    (h : ∀ b ∈ terms.image key, ∀ j, lower b ≤ j →
      bound b ≤ ∑ a ∈ terms.filter (fun a => key a = b), values a j)
    (within : ∀ b ∈ terms.image key, lower b ≤ argument b) :
    (∑ b ∈ terms.image key, bound b) ≤ ∑ a ∈ terms, values a (argument (key a)) := by
  calc
    _ ≤ ∑ b ∈ terms.image key, ∑ a ∈ terms.filter (fun a => key a = b),
        values a (argument b) := sum_le_sum fun b hb => h b hb _ (within b hb)
    _ = ∑ b ∈ terms.image key, ∑ a ∈ terms.filter (fun a => key a = b),
        values a (argument (key a)) := by
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ = _ := sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem key ha) _

/-- A cutoff at excess four lets a finite table certify the minimum over
all possible excesses above a group's lower limit. -/
theorem lower_bound_vanishing_tail (value : ℕ → ℤ) (lower : ℕ) (bound : ℤ)
    (stop : ∀ j, 4 ≤ j → value j = 0) (nonpositive : bound ≤ 0)
    (checked : ∀ j, lower ≤ j → j < 4 → bound ≤ value j)
    (j : ℕ) (within : lower ≤ j) : bound ≤ value j := by
  by_cases below : j < 4
  · exact checked j within below
  · simpa [stop j (by omega)] using nonpositive

/-- In a gap, an incoming switch followed by an outgoing switch would use
the same site twice. Avoiding those adjacent pairs leaves an outgoing
prefix followed by an incoming suffix. -/
theorem gap_choices_prefix (choices : List Bool)
    (legal : choices.IsChain (fun prev next => next = true → prev = true)) :
    ∃ outgoing incoming : ℕ,
      choices = List.replicate outgoing true ++ List.replicate incoming false := by
  let ordered : Bool → Bool → Prop := fun prev next => next = true → prev = true
  let : Trans ordered ordered ordered :=
    ⟨fun left right h => left (right h)⟩
  have pairwise : choices.Pairwise ordered := List.isChain_iff_pairwise.mp legal
  clear legal
  induction choices with
  | nil => exact ⟨0, 0, rfl⟩
  | cons head tail ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp pairwise
    cases head
    · have body : tail = List.replicate tail.length false := by
        apply List.eq_replicate_length.mpr
        intro bit mem
        cases bit
        · rfl
        · have impossible : false = true := first true mem rfl
          cases impossible
      refine ⟨0, tail.length + 1, ?_⟩
      simpa [List.replicate_succ] using (congrArg (List.cons false) body)
    · obtain ⟨outgoing, incoming, body⟩ := ih rest
      refine ⟨outgoing + 1, incoming, ?_⟩
      simpa [List.replicate_succ] using (congrArg (List.cons true) body)

/-- At a given prefix cut, the switch sites are exactly all interior sites
apart from that cut. The resulting product is the gap polynomial factor. -/
theorem gap_product_omit {R : Type*} [CommMonoid R] {s : ℕ} (cut : Fin (s + 1))
    (factor : Fin (s + 1) → R) :
    (∏ i : Fin s, factor (cut.succAbove i)) = ∏ i ∈ univ.erase cut, factor i := by
  rw [← prod_image (fun i _ j _ eq => Fin.succAbove_right_injective eq),
    Fin.image_succAbove_univ]
  congr 1
  ext i
  simp

/-- Twice the centered interval-basis coefficient after squaring the
gap factor with its central atom removed, for gap lengths at least two. -/
theorem centered_gap_square_coefficient (ell j : ℤ) (long : 2 ≤ ell)
    (low : 1 ≤ j) (high : j ≤ ell) :
    0 ≤ 2 * (ell + 1)^2 - 2 * (ell - j) * (ell - j + 1) - j * (j + 1) - 4 * (ell + 1) := by
  let x := j - 1
  let y := ell - j
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hy : 0 ≤ y := by dsimp [y]; omega
  have large : 1 ≤ x + y := by dsimp [x, y]; omega
  have rewrite :
      2 * (ell + 1)^2 - 2 * (ell - j) * (ell - j + 1) - j * (j + 1) - 4 * (ell + 1) =
        x^2 + 4 * x * y + x + 2 * y - 2 := by dsimp [x, y]; ring
  have square : x ≤ x^2 := by
    by_cases empty : x = 0
    · simp [empty]
    · have product := mul_nonneg hx (show 0 ≤ x - 1 by omega)
      nlinarith
  rw [rewrite]
  nlinarith [mul_nonneg hx hy]

end WangSorting.GroupedFirstStrip
