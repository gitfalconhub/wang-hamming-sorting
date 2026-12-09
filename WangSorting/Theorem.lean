import WangSorting.Insertion
import WangSorting.WordBridge

namespace WangSorting
open WangEight.Words

/-- The fixed-weight cutoff-two theorem for a list center. -/
theorem sorted_volume_two_list (xs : List Bool) (d : Nat) (hd : 2*d < xs.length) :
    WangEight.Original.volume xs.length 2 d (asWord xs) ≤
      WangEight.Original.volume (sortedWord xs).length 2 d (asWord (sortedWord xs)) := by
  have hl : (sortedWord xs).length = xs.length := by
    rw [word_length_counts (sortedWord xs),count_sorted_false,count_sorted_true,← word_length_counts]
  rw [two_word_volume xs d hd,two_word_volume (sortedWord xs) d (hl ▸ hd)]
  rw [count_sorted_false,count_sorted_true]
  exact Nat.add_le_add_left (by simpa only [arcPairs,drift,count_sorted_false,count_sorted_true] using arcPairs_sorted_radius xs d) _

private def bits {n} (y : Word n) : List Bool :=
  (List.finRange n).map (fun i => decide (y i = 1))

private theorem bits_length {n} (y : Word n) : (bits y).length = n := by simp [bits]

/-- Number of one bits in the original finite-coordinate representation. -/
def weight {n} (y : Word n) : Nat := (Finset.univ.filter (fun i => y i = 1)).card

private theorem bits_count {n} (y : Word n) : (bits y).count true = weight y := by
  have h := (List.nodup_finRange n).card_eq_countP (P := fun i => y i = 1)
  simpa [bits,List.count_eq_countP,Function.comp_def,weight] using h.symm

/-- Place all the ones in the first positions, preserving the original Hamming weight. -/
def sortedCenter {n} (y : Word n) : Word n :=
  fun i => if i.val < weight y then 1 else 0

private theorem sorted_get (xs : List Bool) (i : Fin (sortedWord xs).length) :
    asWord (sortedWord xs) i = if i.val < xs.count true then 1 else 0 := by
  by_cases h : i.val < xs.count true
  · have h' : i.val < (List.replicate (xs.count true) true).length := by simpa using h
    simp [asWord, sortedWord, List.getElem_append_left h', h]
  · have h' : (List.replicate (xs.count true) true).length ≤ i.val := by simpa using Nat.le_of_not_lt h
    simp [asWord, sortedWord, List.getElem_append_right h', h]

private theorem volume_congr {n m k d : Nat} (h : n=m) (x : Word n) (y : Word m)
    (he : ∀ i : Fin n, x i = y (Fin.cast h i)) :
    WangEight.Original.volume n k d x = WangEight.Original.volume m k d y := by
  subst m
  have : x = y := funext he
  rw [this]

/-- Transport a sorting inequality on the finite Boolean lists to Wang's original
finite-coordinate words at the same cutoff and radius. -/
theorem sorted_volume_of_list {n k d : Nat} (y : Word n)
    (base : ∀ xs : List Bool, xs.length = n →
      WangEight.Original.volume xs.length k d (asWord xs) ≤
        WangEight.Original.volume (sortedWord xs).length k d (asWord (sortedWord xs))) :
    WangEight.Original.volume n k d y ≤ WangEight.Original.volume n k d (sortedCenter y) := by
  let xs := bits y
  have hx : xs.length = n := bits_length y
  have hs : (sortedWord xs).length = n := by
    rw [word_length_counts (sortedWord xs),count_sorted_false,count_sorted_true,← word_length_counts, hx]
  have unpack (i : Fin xs.length) : asWord xs i = y (Fin.cast hx i) := by
    have binary (v : Fin 2) : (if v = 1 then (1 : Fin 2) else 0) = v := by
      fin_cases v <;> decide
    simpa [asWord,xs,bits,Fin.cast] using binary (y (Fin.cast hx i))
  have pack (i : Fin (sortedWord xs).length) :
      asWord (sortedWord xs) i = sortedCenter y (Fin.cast hs i) := by
    rw [sorted_get,bits_count]
    rfl
  calc
    _ = WangEight.Original.volume xs.length k d (asWord xs) := (volume_congr hx _ _ unpack).symm
    _ ≤ WangEight.Original.volume (sortedWord xs).length k d (asWord (sortedWord xs)) :=
      base xs hx
    _ = _ := volume_congr hs _ _ pack

/-- Wang's fixed-weight comparison (Remark 4) at cutoff two in the original word coordinates.
The sorted center has precisely as many initial ones as the given center has ones overall. -/
theorem wang_sorted_cutoff_two {n d : Nat} (hd : 2*d < n) (y : Fin n → Fin 2) :
    WangEight.Original.volume n 2 d y ≤ WangEight.Original.volume n 2 d (sortedCenter y) := by
  apply sorted_volume_of_list y
  intro xs hx
  exact sorted_volume_two_list xs d (hx.symm ▸ hd)

end WangSorting
