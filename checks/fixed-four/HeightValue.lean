import GradeValue

/-! The normalized sum extracted from a word has exactly the signed
increment proved in SiteColumns. -/
namespace WangSorting.HeightValue

open WangSorting WangSorting.Selections WangSorting.MaskSites WangSorting.GradeValue
open WangSorting.WordRoot Finset
set_option maxHeartbeats 2200000

theorem shift (m c : ℤ) (z : List ℤ) :
    value m c (z.map (· + 1)) = value m c z := by
  unfold value
  rw [map_sel,map_sel,map_sel]
  have p : sel z 2 (fun v => pair m c (v.map (· + 1))) = sel z 2 (pair m c) := by
    apply congr_sel
    intro u hu
    obtain ⟨a,b,rfl⟩ := two_list hu
    simp only [List.map_cons,List.map_nil,pair,alt]
    congr 1
    ring
  have t : sel z 3 (fun v => triple m c (v.map (· + 1))) = sel z 3 (triple m c) := by
    apply congr_sel
    intro u hu
    obtain ⟨a,b,e,rfl⟩ := three_list hu
    simp only [List.map_cons,List.map_nil,triple,add_sub_add_right_eq_sub]
  have q : sel z 4 (fun v => quad m c (v.map (· + 1))) = sel z 4 (quad m c) := by
    apply congr_sel
    intro u hu
    cases u with
    | nil => simp at hu
    | cons a u =>
      simp at hu
      obtain ⟨b,e,g,rfl⟩ := three_list hu
      simp only [List.map_cons,List.map_nil,quad,alt]
      congr 1
      ring
  rw [p,t,q]

theorem restore (m c : ℤ) (H : ℕ → ℤ) (w : ℕ) :
    value m c (0 :: seg H w) - value m c (seg H w) =
      DenseColumn.increment H m (-c) (w+1) := by
  have first : value m c (0 :: seg H w) - value m c (seg H w) =
      sel (seg H w) 1 (fun v => pair m c (0::v)) +
      sel (seg H w) 2 (fun v => triple m c (0::v)) -
      sel (seg H w) 3 (fun v => quad m c (0::v)) := by
    simp only [value,sel]
    abel
  rw [first,sum_last H w 0,sum_last H w 1,sum_last H w 2,
    ← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro b hb
  have hi := (mem_Ico.mp hb).1
  rw [zero_sel,one_sum H b hi,two_sum H b hi]
  simp only [List.nil_append,List.cons_append,pair,triple,quad,alt,sub_zero,zero_sub,
    neg_neg,DenseColumn.column, ← add_sub_assoc]
  congr 1
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  unfold DenseColumn.fee
  congr 1
  ring

theorem insert (m c : ℤ) (u : List Bool) (H : ℕ → ℤ) (w : ℕ)
    (hz : seg H w = (sites u).map (· + 1)) :
    value m c (sites (true :: (u ++ [false]))) - value m c (sites u) =
      DenseColumn.increment H m (-c) (w+1) := by
  have t : sites (true :: (u ++ [false])) = 0 :: seg H w := by
    simp [hz,sites,sites_append]
  rw [t, ← shift m c (sites u), ← hz,restore]

end WangSorting.HeightValue
