import Mathlib.Tactic

namespace WangSorting.QuartetFirstStripGapCharges

/-- The three-shell payment when the two old long gaps each have slack one. -/
theorem twin_gaps_charge (a₁ a₂ a₃ : ℚ)
    (h₁ : 2 ≤ a₁) (h₂ : 1 ≤ a₂) (h₃ : 0 ≤ a₃) :
    a₂ + 2 * a₁ + 4 ≤ 3 * (a₁ + a₂ + a₃) := by
  linarith

/-- One old gap of slack two needs a factor seven halves. -/
theorem single_gap_charge (a₁ a₂ a₃ : ℚ)
    (h₁ : 1 ≤ a₁) (h₂ : 1 ≤ a₂) (h₃ : 0 ≤ a₃) :
    a₂ + 2 * a₁ + 4 ≤ (7 / 2) * (a₁ + a₂ + a₃) := by
  linarith

theorem residual_one_charge (a₁ a₂ : ℚ) (h₁ : 1 ≤ a₁) (h₂ : 1 ≤ a₂) :
    a₁ + 2 ≤ 2 * (a₁ + a₂) := by
  linarith

/-- Sufficient destination counts after deleting one of the eligible peers. -/
theorem independent_charge_bounds (p : ℚ) (hp : 14 ≤ p) :
    3 / (p - 9) ≤ 1 ∧ (2 * (7 / 2)) / (p - 6) ≤ 1 := by
  constructor
  · apply (div_le_iff₀ (show 0 < p - 9 by linarith)).2
    linarith
  · apply (div_le_iff₀ (show 0 < p - 6 by linarith)).2
    linarith

private def chooseTwo (x : ℚ) : ℚ := x * (x - 1) / 2

/-- The sorted reserve pays the independent and adjacent-support allowances. -/
theorem reserve (p : ℚ) (hp : 14 ≤ p) :
    34 * p - 62 + 29 + 36 * (p - 4) + 19 * chooseTwo (p - 4) <
      p * (2 * p^2 + 1) / 3 - 2 * p - chooseTwo (p - 1) := by
  apply sub_pos.mp
  have eq : p * (2 * p^2 + 1) / 3 - 2 * p - chooseTwo (p - 1) -
        (34 * p - 62 + 29 + 36 * (p - 4) + 19 * chooseTwo (p - 4)) =
          70 + (382 / 3) * (p - 14) + 18 * (p - 14)^2 + (2 / 3) * (p - 14)^3 := by
    unfold chooseTwo
    ring
  rw [eq]
  have hv : 0 ≤ p - 14 := by linarith
  positivity

/-- A smaller coefficient budget stays below the reserve when an additional
site is declared nonunit, provided each local budget is antitone. -/
theorem prefix_upper_monotone {ι α : Type*} [DecidableEq α] (terms : Finset ι)
    (sites : ι → Finset α) (budget : ι → ℕ → ℕ)
    (ordered : ∀ i ∈ terms, Antitone (budget i))
    {a b : Finset α} (hab : a ⊆ b) :
    (∑ i ∈ terms, budget i ((sites i ∩ b).card)) ≤
      ∑ i ∈ terms, budget i ((sites i ∩ a).card) := by
  apply Finset.sum_le_sum
  intro i hi
  apply ordered i hi
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hab (Finset.mem_inter.mp hx).2⟩

section FiniteCertificate

private def slacks : ℕ → ℕ → List (List ℕ)
  | 0, total => if total = 0 then [[]] else []
  | slots + 1, total =>
      (List.range (total + 1)).flatMap fun first =>
        (slacks slots (total - first)).map (first :: ·)

private def supportBits : List ℕ → ℕ → ℕ
  | [], _ => 0
  | s :: tail, position =>
      if tail.isEmpty then 0
      else
        let next := position + 2 + s
        (2 ^ (next - 1)) + supportBits tail next

/-- Local budgets by the number of selected peers known to be longer than one.
They are the maxima of the truncated gap polynomials in the companion replay. -/
private def independentBudget : ℕ → ℕ → List ℕ → List ℕ
  | 0, 0, [1, 1] => [20, 6, 1]
  | 0, 0, [2] => [16, 5, 1]
  | 0, 1, [1] => [19, 6, 1]
  | 1, 0, [1] => [15, 5, 1]
  | 0, 2, [] => [15, 5, 1]
  | 1, 1, [] => [14, 5, 1]
  | 2, 0, [] => [11, 4, 1]
  | _, _, _ => []

private def adjacentBudget : ℕ → ℕ → List ℕ → List ℕ
  | 4, 0, [] => [4, 1]
  | 3, 1, [] => [8, 2]
  | 2, 2, [] => [8, 1]
  | 1, 3, [] => [7, 1]
  | 0, 4, [] => [2]
  | 3, 0, [1] => [5, 1]
  | 2, 1, [1] => [9, 1]
  | 1, 2, [1] => [8]
  | 0, 3, [1] => [1]
  | 2, 0, [2] => [4]
  | 1, 1, [2] => [6]
  | 0, 2, [2] => [1]
  | 1, 0, [3] => [2]
  | 2, 0, [1, 1] => [6]
  | 1, 1, [1, 1] => [8]
  | 0, 2, [1, 1] => [1]
  | 1, 0, [1, 2] => [2]
  | _, _, _ => []

private abbrev Budget := ℕ × List ℕ

private def profileBudgets (p extra : ℕ) : List Budget :=
  (slacks (p - extra / 2) extra).filterMap fun gaps =>
    let r := gaps.headD 0
    let l := gaps.getLastD 0
    let interior := gaps.tail.dropLast
    let rest := (List.range' 1 4).flatMap fun s => List.replicate (interior.count s) s
    let values := if extra = 2 then independentBudget r l rest else adjacentBudget r l rest
    if values.isEmpty then none else some (supportBits gaps 0, values)

private def fixNonunit (site : ℕ) (budgets : List Budget) : List Budget :=
  budgets.filterMap fun (support, values) =>
    if support.testBit site then
      if values.tail.isEmpty then none else some (support, values.tail)
    else some (support, values)

private def verifyPrefixes (lower n : ℕ) : ℕ → ℕ → List Budget → Bool
  | 0, _, budgets => (budgets.map fun entry => entry.2.headD 0).sum < lower
  | more + 1, next, budgets =>
      if (budgets.map fun entry => entry.2.headD 0).sum < lower then true
      else (List.range' next (n - more - next)).all fun site =>
        verifyPrefixes lower n more (site + 1) (fixNonunit site budgets)

private def verifyRunCount (p : ℕ) : Bool :=
  let lower := p*(2*p*p+1)/3 - 2*p - (p-1)*(p-2)/2
  verifyPrefixes lower (2*p-1) 7 0 (profileBudgets p 2 ++ profileBudgets p 4)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
theorem check_half_run_count_11 : verifyRunCount 11 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
theorem check_half_run_count_12 : verifyRunCount 12 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
theorem check_half_run_count_13 : verifyRunCount 13 = true := by decide +kernel

end FiniteCertificate

#print axioms twin_gaps_charge
#print axioms single_gap_charge
#print axioms residual_one_charge
#print axioms independent_charge_bounds
#print axioms reserve
#print axioms prefix_upper_monotone
#print axioms check_half_run_count_11
#print axioms check_half_run_count_12
#print axioms check_half_run_count_13

end WangSorting.QuartetFirstStripGapCharges
