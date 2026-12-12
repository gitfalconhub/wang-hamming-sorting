import TraceThree
import MaskSites

/-! Reindex the exact three-mark coefficient by before-one levels. -/

namespace WangSorting.TraceThreeSites

open WangSorting.TraceWords WangSorting.TraceFour WangSorting.TraceThree
  WangSorting.WordRoot WangSorting.MaskSites

def B (m x : ℤ) := (4-ShiftedSites.S x) + (4-ShiftedSites.S (1-m-x))
def H (m x : ℤ) := ShiftedSites.edge m x + B m x

def tripleVal (m c : ℤ) : List ℤ → ℤ
  | [p,q,r] => H m (q-p-c) + H m (r-q-c) + H m (1-m-(r-p-c))
  | _ => 0

theorem raw_eq_H (m x : ℤ) : raw m x = H m x := by
  rw [raw_shifted,H,B,add_assoc]

theorem marks_plain (a : List Bool) (cs : Mask) (r : ℤ) :
    marks r (a.map some ++ cs) = marks (r + WordRoot.score a) cs := by
  induction a generalizing r with
  | nil => simp [WordRoot.score]
  | cons b a ih =>
    simp only [List.map_cons,List.cons_append,marks,ih,score_cons]
    congr 1
    omega

theorem marks_end (a : List Bool) (r : ℤ) :
    marks r (a.map some) = [] := by
  simpa [marks] using marks_plain a [] r

theorem cut_plain (a : List Bool) (cs : Mask) :
    cut (a.map some ++ (none :: cs)) = (a,cs) := by
  induction a <;> simp_all [cut]

theorem cut_end (a : List Bool) : cut (a.map some) = (a,[]) := by
  induction a <;> simp_all [cut]

theorem split_mark (cs : Mask) (k : ℕ) (hk : cs.count none = k+1) :
    ∃ (a : List Bool) (ds : Mask), cs = a.map some ++ (none :: ds) ∧ ds.count none = k := by
  exact ⟨(cut cs).1,(cut cs).2,cut_split cs k hk⟩

theorem split_end (cs : Mask) (hk : cs.count none = 0) :
    ∃ a : List Bool, cs = a.map some := ⟨(cut cs).1,cut_last cs hk⟩

/-- The third arc goes through the end and then the beginning of the list. -/
theorem mask_edges (cs : Mask) (hc : cs.count none = 3) (d : ℕ) :
    maskValue d cs = tripleVal (((erase cs).length : ℤ) - 2*d - 1)
      (((erase cs).count true : ℤ) - 1 - d) (marks 0 cs) := by
  obtain ⟨a,u,rfl,hu⟩ := split_mark cs 2 hc
  obtain ⟨b,v,rfl,hv⟩ := split_mark u 1 hu
  obtain ⟨f,w,rfl,hw⟩ := split_mark v 0 hv
  obtain ⟨e,rfl⟩ := split_end w hw
  let m : ℤ := 3 + (b.length:ℤ) + f.length + (e++a).length - 2*d - 1
  let c : ℤ := 3 + (b.count true:ℤ) + f.count true + (e++a).count true - 1 - d
  let p := WordRoot.score a
  let q := p + 1 + WordRoot.score b
  let r := q + 1 + WordRoot.score f
  have hm : ((a ++ true :: (b ++ true :: (f ++ true :: e))).length : ℤ) - 2*d - 1 = m := by
    simp [m]
    omega
  have hc' : ((a ++ true :: (b ++ true :: (f ++ true :: e))).count true : ℤ) - 1 - d = c := by
    simp [c]
    omega
  have wrap : offset c (e ++ a) = 1-m-(r-p-c) := by
    have ha := word_length_counts a
    have hb := word_length_counts b
    have hf := word_length_counts f
    have he := word_length_counts e
    simp only [offset,List.count_append,List.length_append,c,m,r,q,p,WordRoot.score]
    omega
  have map_self (xs : List Bool) : xs.map (fun x => x) = xs := List.map_id xs
  simp only [maskValue,cut_plain,cut_end,marks_plain,marks,marks_end,zero_add,
    erase,List.map_append,List.map_cons,List.map_map,Function.comp_def,Option.getD,
    map_self]
  rw [hm,hc']
  change value b f (e++a) d = tripleVal m c [p,q,r]
  rw [value_edges b f (e++a) d m c rfl rfl,wrap,tripleVal,
    show offset c b = q-p-c by simp only [q,WordRoot.score,offset]; omega,
    show offset c f = r-q-c by simp only [r,WordRoot.score,offset]; omega]
  simp only [raw_eq_H]

/-- Exact signed contribution of all triples of minority sites. -/
theorem third_sites (xs : List Bool) (d : ℕ) :
    part 4 d xs 3 = sel (sites xs) 3
      (tripleVal ((xs.length : ℤ) - 2*d - 1) ((xs.count true : ℤ) - 1 - d)) := by
  rw [part_three]
  have h := expansion xs 3 0 (tripleVal ((xs.length : ℤ) - 2*d - 1) ((xs.count true : ℤ) - 1 - d))
  simp at h
  rw [← h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cs hcs
  obtain ⟨hc,he⟩ := mask_spec xs 3 cs hcs
  rw [mask_edges cs hc d,he]

end WangSorting.TraceThreeSites
