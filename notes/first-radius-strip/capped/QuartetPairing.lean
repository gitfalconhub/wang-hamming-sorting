import Mathlib.Tactic

namespace WangSorting.QuartetPairing

open Finset

/-- A rooted positive candidate with a fixed triple can receive at most one
fixed-mark shell candidate when inserting its first cut adds that cut's
prefix length to its mismatch count. -/
theorem shell_card_le_count {Cut Root : Type*} [DecidableEq Root]
    (shells : Finset Cut) (roots : Finset Root) (removeFirst : Cut → Root)
    (firstCut : Cut → Nat) (cost : Root → Nat) (radius : Nat)
    (shellCost : ∀ c ∈ shells, cost (removeFirst c) + firstCut c = radius)
    (rootMembership : ∀ c ∈ shells, cost (removeFirst c) ≤ radius → removeFirst c ∈ roots)
    (recover : ∀ a ∈ shells, ∀ b ∈ shells,
      removeFirst a = removeFirst b → firstCut a = firstCut b → a = b) :
    shells.card ≤ roots.card := by
  apply Finset.card_le_card_of_injOn removeFirst
  · intro c hc
    have exactCost := shellCost c hc
    exact rootMembership c hc (by omega)
  · intro a ha b hb sameRoot
    have left := shellCost a ha
    have right := shellCost b hb
    rw [sameRoot] at left
    exact recover a ha b hb sameRoot (by omega)

def balancedPairs (s : Nat) : Nat := (s/2) * (s-s/2)

private theorem balancedPairs_lower (s : Nat) : s*s ≤ 4*balancedPairs s+1 := by
  let a := s/2
  let b := s-s/2
  have sum : s = a+b := by dsimp [a,b]; omega
  have split : b = a ∨ b = a+1 := by dsimp [a,b]; omega
  change s*s ≤ 4*(a*b)+1
  rcases split with h|h <;> rw [sum,h] <;> nlinarith

/-- Choosing short peers at the two ends of each sorted color group supplies
enough three-cut word placements for the large-run count comparison. -/
theorem enough_balanced_triplets (p s₀ s₁ : Nat) (large : 7 ≤ p)
    (available : s₀ = p-3 ∨ s₁ = p-3 ∨ p-2 ≤ s₀+s₁) :
    p.choose 2 ≤ 8*(balancedPairs s₀+balancedPairs s₁) := by
  have nearFull : p*(p-1)+4 ≤ 4*((p-3)*(p-3)) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
    have ha : 7+k-1 = k+6 := by omega
    have hb : 7+k-3 = k+4 := by omega
    rw [ha,hb]
    nlinarith
  have joint : p*(p-1)+8 ≤ 2*((p-2)*(p-2)) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
    have ha : 7+k-1 = k+6 := by omega
    have hb : 7+k-2 = k+5 := by omega
    rw [ha,hb]
    nlinarith
  have left := balancedPairs_lower s₀
  have right := balancedPairs_lower s₁
  rw [Nat.choose_two_right]
  rcases available with h|h|h
  · rw [h] at left ⊢
    omega
  · rw [h] at right ⊢
    omega
  · have prod := Nat.mul_le_mul h h
    have squares : (s₀+s₁)*(s₀+s₁) ≤ 2*(s₀*s₀)+2*(s₁*s₁) := by
      exact_mod_cast (show ((s₀:ℤ)+s₁)*((s₀:ℤ)+s₁) ≤
        2*((s₀:ℤ)*s₀)+2*((s₁:ℤ)*s₁) by nlinarith [sq_nonneg ((s₀:ℤ)-s₁)])
    omega

theorem enough_edge_triplets (p : Nat) (small : 4 ≤ p ∧ p ≤ 6) :
    p.choose 2 ≤ if p = 4 then 11 else 16 := by
  obtain ⟨lo,hi⟩ := small
  interval_cases p <;> decide

/-- The gap range for equal peers of length at least sixteen is covered by
the two translated orthants and the two sets of parallel strips. -/
theorem uniform_peer_regions {L g : Nat} (lower : L ≤ 2*g)
    (upper : g < 2*L) :
    (∃ a b : Nat, L = 16+2*a+b ∧ g = 8+a+b) ∨
    (∃ a b : Nat, L = 16+a+b ∧ g = 24+2*a+b) ∨
    (∃ u : Nat, u ≤ 14 ∧ g+7 = L+u) ∨
    (∃ u : Nat, u ≤ 6 ∧ g+7 = 2*L+u) := by
  by_cases low : g+8 ≤ L
  · exact Or.inl ⟨L-g-8, 2*g-L, by omega, by omega⟩
  by_cases center : g < L+8
  · exact Or.inr (Or.inr (Or.inl ⟨g+7-L, by omega, by omega⟩))
  by_cases high : g+8 ≤ 2*L
  · exact Or.inr (Or.inl ⟨g-L-8, 2*L-g-8, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨g+7-2*L, by omega, by omega⟩))

#print axioms shell_card_le_count
#print axioms enough_balanced_triplets
#print axioms enough_edge_triplets
#print axioms uniform_peer_regions

end WangSorting.QuartetPairing
