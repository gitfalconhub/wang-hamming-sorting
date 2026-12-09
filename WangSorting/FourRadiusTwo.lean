import WangSorting.FourUpper
import WangSorting.FourSortedLower
import WangSorting.Rotations
import WangSorting.FourSmall

namespace WangSorting

open WangEight.Words Flips

/-- Fixed-weight sorting for every length and center at cutoff four and radius two. -/
theorem wang_sorted_cutoff_four_radius_two {n : Nat} (hd : 4 < n) (y : Word n) :
    WangEight.Original.volume n 4 2 y ≤ WangEight.Original.volume n 4 2 (sortedCenter y) := by
  by_cases small : n ≤ 9
  · exact Four.radius_two_small_word y hd small
  have : NeZero n := ⟨by omega⟩
  by_cases few : (marks y).card ≤ 2
  · exact (Rotations.few_changes y 2 few).le
  have even := marks_even y
  have hfour : 4 ≤ (marks y).card := by omega
  exact (volume_radius_two_upper (by omega) y hfour).trans
    (SortedLower.sorted_volume_lower_of_marks (by omega) y hfour)

/-- Fixed-weight sorting at cutoff four for all proper Hamming radii at most two. -/
theorem wang_sorted_cutoff_four_small_radius {n d : Nat} (hd : 2*d < n)
    (hsmall : d ≤ 2) (y : Word n) :
    WangEight.Original.volume n 4 d y ≤ WangEight.Original.volume n 4 d (sortedCenter y) := by
  by_cases h : d = 2
  · subst d
    exact wang_sorted_cutoff_four_radius_two (by omega) y
  · exact sorted_volume_large_cutoff (by omega) y

end WangSorting
