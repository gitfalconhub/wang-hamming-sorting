import TraceTwo
import MaskSites
import DenseOffset

/-! Reindex the two marked terms by before-one heights.
The correction B is charged once for each possible third site. -/
namespace WangSorting.TraceTwoSites

open WangSorting WangSorting.TraceWords WangSorting.TraceFour WangSorting.TraceTwo
  WangSorting.WordRoot WangSorting.MaskSites WangSorting.ShiftedSites

def B (m x : ℤ) := (4 - S x) + (4 - S (1-m-x))

def pairVal (m c w fixed : ℤ) (hs : List ℤ) :=
  fixed + DenseOffset.price m (-c) (-alt hs) - (w-2)*B m (-alt hs-c)

def constant (xs : List Bool) (d : ℕ) :=
  TraceTwo.fixed d (xs.count true-2) + TraceTwo.fixed d (xs.count false)

theorem directed_shift (d h g : ℕ) (w : ℤ) :
    directed d h g =
      E ((h:ℤ)+g+1-2*d) (w-1-d) ((d:ℤ)-h) - (w-2)*(4-S ((d:ℤ)-h)) := by
  unfold directed E S TraceTwo.U
  by_cases a : (d:ℤ)-h < 0
  · simp only [if_pos a, if_pos (by omega : (d:ℤ)-h-1 < 0),
      if_pos (by omega : (d:ℤ)-h-2 < 0)]
    ring
  by_cases b : (d:ℤ)-h = 0
  · have e : d=h := by omega
    subst d
    norm_num
    ring
  by_cases j : (d:ℤ)-h = 1
  · rw [show (d:ℤ) = (h:ℤ)+1 by omega]
    simp only [show (h:ℤ)+1-h = 1 by omega]
    norm_num
    ring
  simp only [if_neg a,if_neg b,if_neg j,if_neg (by omega : ¬ (d:ℤ)-h-1 < 0),
    if_neg (by omega : ¬ (d:ℤ)-h-2 < 0)]
  ring

theorem pair_shift (d h g : ℕ) (w m c v : ℤ)
    (hm : m = (h:ℤ)+g+1-2*d) (hc : c = w-1-d) (hv : v-c = (d:ℤ)-h) :
    directed d h g + directed d g h =
      DenseOffset.price m (-c) v - (w-2)*B m (v-c) := by
  rw [directed_shift d h g w, directed_shift d g h w,
    show (g:ℤ)+h+1-2*d = m by omega, ← hm, ← hc, ← hv,
    show (d:ℤ)-g = 1-m-(v-c) by omega]
  unfold DenseOffset.price B
  rw [neg_neg, ← sub_eq_add_neg]
  ring

theorem second_sites (xs : List Bool) (d : ℕ) :
    part 4 d xs 2 = sel (sites xs) 2
      (pairVal ((xs.length : ℤ) - 2*d - 1) ((xs.count true : ℤ) - 1 - d)
        (xs.count true : ℤ) (constant xs d)) := by
  rw [part_two]
  have h := expansion xs 2 0
    (pairVal ((xs.length : ℤ) - 2*d - 1) ((xs.count true : ℤ) - 1 - d)
      (xs.count true : ℤ) (constant xs d))
  simp at h
  rw [← h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cs hcs
  obtain ⟨hc,he⟩ := mask_spec xs 2 cs hcs
  have hl : cs.length = xs.length := by
    simpa [TraceFour.erase] using congrArg List.length he
  have a := arc_marks cs 0
  rw [hc,if_pos (by decide)] at a
  have y := cost_arc cs false
  simp [hc,he] at y
  have z := cost_sum cs
  have e := pair_shift d (cost false cs) (cost true cs) (xs.count true)
    ((xs.length : ℤ)-2*d-1) ((xs.count true : ℤ)-1-d) (-alt (marks 0 cs))
    (by omega) rfl (by omega)
  unfold pairVal constant
  rw [add_assoc, e]
  ring

end WangSorting.TraceTwoSites
