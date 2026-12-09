import WangSorting.SharpCore
import WangSorting.CoreCertificateSix
import WangSorting.FourRadiusTwo
import WangSorting.RunCore
import WangSorting.CoreCertificateStrict
import WangSorting.CoreCertificateStrictFive

namespace WangSorting

open WangEight.Original

/-- At cutoff four, Wang's fixed-weight comparison holds at radius three
for every word of an eligible length. -/
theorem wang_sorted_cutoff_four_radius_three {n : Nat} (h : 6 < n) (y : WangEight.Words.Word n) :
    volume n 4 3 y ≤ volume n 4 3 (sortedCenter y) := by
  apply RunReduction.cutoff_four_from_strict_core 3 _ h y
  intro ls he hlo hcap hsum
  apply CoreCertificate.strict_three ls ⟨ls.length/2, by omega⟩ hlo _ hsum
  intro l hl
  exact ⟨Nat.succ_le_of_lt (hcap l hl).1, (hcap l hl).2⟩

/-- At cutoff four, Wang's fixed-weight comparison holds at radius four
for every word of an eligible length. -/
theorem wang_sorted_cutoff_four_radius_four {n : Nat} (h : 8 < n) (y : WangEight.Words.Word n) :
    volume n 4 4 y ≤ volume n 4 4 (sortedCenter y) := by
  apply RunReduction.cutoff_four_from_strict_core 4 _ h y
  intro ls he hlo hcap hsum
  apply CoreCertificate.strict_four ls ⟨ls.length/2, by omega⟩ hlo _ hsum
  intro l hl
  exact ⟨Nat.succ_le_of_lt (hcap l hl).1, (hcap l hl).2⟩

/-- At cutoff four, Wang's fixed-weight comparison holds at radius five
for every word of an eligible length. -/
theorem wang_sorted_cutoff_four_radius_five {n : Nat} (h : 10 < n) (y : WangEight.Words.Word n) :
    volume n 4 5 y ≤ volume n 4 5 (sortedCenter y) := by
  apply RunReduction.cutoff_four_from_strict_core 5 _ h y
  intro ls he hlo hcap hsum
  apply CoreCertificate.strict_five ls ⟨ls.length/2, by omega⟩ hlo _ hsum
  intro l hl
  exact ⟨Nat.succ_le_of_lt (hcap l hl).1, (hcap l hl).2⟩

/-- The kernel-checked cutoff-four comparison from radius zero through five. -/
theorem wang_sorted_cutoff_four_radius_at_most_five {n d : Nat} (hp : 2*d < n)
    (hd : d ≤ 5) (y : WangEight.Words.Word n) :
    volume n 4 d y ≤ volume n 4 d (sortedCenter y) := by
  rcases (show d≤2 ∨ d=3 ∨ d=4 ∨ d=5 by omega) with small | rfl | rfl | rfl
  · exact wang_sorted_cutoff_four_small_radius hp small y
  · exact wang_sorted_cutoff_four_radius_three hp y
  · exact wang_sorted_cutoff_four_radius_four hp y
  · exact wang_sorted_cutoff_four_radius_five hp y

/-- At cutoff four, Wang's fixed-weight comparison holds at radius six
for every word of an eligible length. -/
theorem wang_sorted_cutoff_four_radius_six {n : Nat} (h : 12 < n) (y : WangEight.Words.Word n) :
    volume n 4 6 y ≤ volume n 4 6 (sortedCenter y) := by
  apply RunReduction.cutoff_four_from_sharp_core 6 _ h y
  intro ls he hlo hcap hsum
  apply CoreCertificate.sharp_six ls ⟨ls.length/2, by omega⟩ hlo _ hsum
  intro l hl
  exact ⟨Nat.succ_le_of_lt (hcap l hl).1, (hcap l hl).2⟩

/-- The kernel-checked cutoff-four comparison from radius zero through six. -/
theorem wang_sorted_cutoff_four_radius_at_most_six {n d : Nat} (hp : 2*d < n)
    (hd : d ≤ 6) (y : WangEight.Words.Word n) :
    volume n 4 d y ≤ volume n 4 d (sortedCenter y) := by
  by_cases h : d≤5
  · exact wang_sorted_cutoff_four_radius_at_most_five hp h y
  · obtain rfl : d=6 := by omega
    exact wang_sorted_cutoff_four_radius_six hp y

end WangSorting
