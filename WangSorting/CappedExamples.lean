import WangSorting.WordBridge
import WangSorting.Theorem

namespace WangSorting.CappedExamples

open WangEight.Words WangEight.Original

private def alternatingPairs (m : Nat) : List Bool := (List.replicate m [true,false]).flatten
private def orderedPairs (m : Nat) : List Bool := List.replicate m true ++ List.replicate m false

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- First surviving alternating base for cutoff four and radius three. -/
theorem radius_three_eight : WangEight.Original.volume 8 4 3 (alternating 8) = 68 ∧
    WangEight.Original.volume 8 4 3 (sortedCenter (alternating 8)) = 73 := by
  have ha : alternating 8 = asWord (alternatingPairs 4) := by funext i; fin_cases i <;> decide +kernel
  have hs : sortedCenter (alternating 8) = asWord (orderedPairs 4) := by funext i; fin_cases i <;> decide +kernel
  rw [hs, ha]
  constructor
  · exact (four_word_volume (alternatingPairs 4) 3 (by decide)).trans (by decide +kernel)
  · exact (four_word_volume (orderedPairs 4) 3 (by decide)).trans (by decide +kernel)

/-- Second surviving alternating base for cutoff four and radius three. -/
theorem radius_three_ten : WangEight.Original.volume 10 4 3 (alternating 10) = 50 ∧
    WangEight.Original.volume 10 4 3 (sortedCenter (alternating 10)) = 111 := by
  have ha : alternating 10 = asWord (alternatingPairs 5) := by funext i; fin_cases i <;> decide +kernel
  have hs : sortedCenter (alternating 10) = asWord (orderedPairs 5) := by funext i; fin_cases i <;> decide +kernel
  rw [hs, ha]
  constructor
  · exact (four_word_volume (alternatingPairs 5) 3 (by decide)).trans (by decide +kernel)
  · exact (four_word_volume (orderedPairs 5) 3 (by decide)).trans (by decide +kernel)

end WangSorting.CappedExamples
