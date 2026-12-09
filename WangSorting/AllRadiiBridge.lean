import WangSorting.AlternatingWords
import WangSorting.OuterCore
import WangSorting.CoreCertificateLowRuns

namespace WangSorting.RunReduction

open WangSorting.RunProfiles WangSorting.LongRun

/-- The cutoff-four gap is nonnegative at any proper radius for a positive
circular run profile with at least twice that radius in circular changes. -/
theorem outer_cutoff_four (d : Nat) (ls : List Nat)
    (hm : 2*d ≤ ls.length) (he : ls.length%2=0)
    (hpos : ∀ l ∈ ls, 0 < l) (hp : 2*d < ls.sum) :
    0 ≤ gap (word true ls) 4 d :=
  outer_from_alternating Alternating.alternating_bases d ls hm he hpos hp

/-- At cutoff four the uniform singleton-to-double extension inequality alone
would imply the fixed-weight comparison at all proper radii and lengths. -/
theorem cutoff_four_of_singleton_growth
    (one : ∀ (left right : List Nat) (r : Nat),
      (left.length+1+right.length)%2=0 →
      (∀ a ∈ left, 0 < a) → (∀ a ∈ right, 0 < a) →
      2*r < (left++1::right).sum →
      gap (word true (left++1::right)) 4 r ≤ gap (word true (left++2::right)) 4 r)
    {n d : Nat} (hn : 2*d < n) (y : WangEight.Words.Word n) :
    WangEight.Original.volume n 4 d y ≤ WangEight.Original.volume n 4 d (sortedCenter y) :=
  cutoff_four_from_singleton_growth one Alternating.alternating_bases hn y


/-- After the verified low-run and high-change comparisons, only the middle
range of run counts needs checking. The run cap works at any proper radius. -/
theorem cutoff_four_from_middle_profiles (d : Nat)
    (base : ∀ ls : List Nat, ls.length%2=0 → 8 ≤ ls.length → ls.length < 2*d →
      (∀ a ∈ ls, 0 < a ∧ a ≤ max 1 (d+1-ls.length/2)) →
      2*d < ls.sum → 0 ≤ gap (word true ls) 4 d)
    {n : Nat} (hn : 2*d < n) (y : WangEight.Words.Word n) :
    WangEight.Original.volume n 4 d y ≤ WangEight.Original.volume n 4 d (sortedCenter y) := by
  refine cutoff_four_from_sharp_core d ?_ hn y
  intro ls parity _ cap proper
  have pos (l : Nat) (h : l ∈ ls) : 0 < l := (cap l h).1
  have nonempty : 0 < ls.length := by
    by_contra! h
    have empty : ls = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty] at proper
  by_cases small : ls.length < 8
  · rcases (show ls.length=2 ∨ ls.length=4 ∨ ls.length=6 by omega) with h | h | h
    · rw [two_run_gap ls d h]
    · exact CoreCertificate.four_run_gap ls 4 d (by decide) h pos proper
    · exact CoreCertificate.six_run_gap ls 4 d (by decide) h pos proper
  · by_cases outer : 2*d ≤ ls.length
    · exact outer_cutoff_four d ls outer parity pos proper
    · exact base ls parity (by omega) (by omega) cap proper

end WangSorting.RunReduction
