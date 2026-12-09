import WangSorting.RunCore
import WangSorting.DynamicSlopeSharp

namespace WangSorting.RunReduction

open WangSorting.RunProfiles WangSorting.LongRun

/-- The positive profile with exactly two circular runs is already sorted. -/
theorem two_run_gap (ls : List Nat) (d : Nat) (hlen : ls.length = 2) :
    gap (word true ls) 4 d = 0 := by
  rcases ls with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp [word, gap, sortedWord, List.count_replicate]
  · simp at hlen

/-- Extending a run whose length reaches the sharpened cap is nondecreasing
at cutoff four. This compares the actual original word counts. -/
theorem extend_sharp_profile (left right : List Nat) (L d : Nat)
    (even : (left.length+1+right.length)%2 = 0)
    (hl : ∀ a ∈ left, 0 < a) (hr : ∀ a ∈ right, 0 < a)
    (cap : max 1 (d+1-(left.length+1+right.length)/2) ≤ L)
    (proper : 2*d < (left++L::right).sum) :
    gap (word true (left++L::right)) 4 d ≤
      gap (word true (left++(L+1)::right)) 4 d := by
  by_cases small : left.length+1+right.length=2
  · have len (l : Nat) : (left++l::right).length=2 := by
      simp only [List.length_append, List.length_cons]
      omega
    rw [two_run_gap _ d (len L), two_run_gap _ d (len (L+1))]
  · apply extend_profile_at_seam left right L d even hl hr proper
    intro B b j half len cnt opp jumps hp
    have cap' : d+1-(left.length+1+right.length)/2 ≤ L :=
      le_trans (le_max_right _ _) cap
    rw [half] at cap'
    exact DynamicSlope.sharp_dynamic B b L d j len (by omega) hp cnt
      (by omega) jumps (by omega)

/-- An end-to-end finite reduction at the sharpened cap, with a statement
in Wang's original word coordinates. -/
theorem cutoff_four_from_sharp_core (d : Nat)
    (base : ∀ ls : List Nat, ls.length%2=0 → ls.length ≤ 4+2*d →
      (∀ a ∈ ls, 0 < a ∧ a ≤ max 1 (d+1-ls.length/2)) →
      2*d < ls.sum → 0 ≤ gap (word true ls) 4 d)
    {n : Nat} (hn : 2*d < n) (y : WangEight.Words.Word n) :
    WangEight.Original.volume n 4 d y ≤ WangEight.Original.volume n 4 d (sortedCenter y) := by
  refine cutoff_four_from_capped_core d (fun m => max 1 (d+1-m/2))
    (fun m => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) ?_ base hn y
  intro left right L
  dsimp only
  intro he _ hl hr hcap hp
  exact extend_sharp_profile left right L d he hl hr hcap hp

end WangSorting.RunReduction
