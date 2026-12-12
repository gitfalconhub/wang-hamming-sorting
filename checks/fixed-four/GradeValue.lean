import Selections
import TraceTwoSites
import TraceThreeSites

/-! The exact fixed-weight potential at cutoff four. -/
namespace WangSorting.GradeValue
open WangSorting WangSorting.TraceWords WangSorting.WordRoot WangSorting.MaskSites

def pair (m c : ℤ) (u : List ℤ) := DenseOffset.price m (-c) (-alt u)

def triple (m c : ℤ) : List ℤ → ℤ
  | [p,q,r] => DenseOffset.raw m (-c) (q-p) (r-p)
  | _ => 0

def quad (m c : ℤ) (u : List ℤ) := ShiftedSites.missing4 m (-alt u-c)

def value (m c : ℤ) (z : List ℤ) :=
  sel z 2 (pair m c) + sel z 3 (triple m c) - sel z 4 (quad m c)


open WangSorting.Selections
set_option maxHeartbeats 2000000

def fee (m c x y : ℤ) := TraceTwoSites.B m (y-x-c)

theorem fee_reverse (m x : ℤ) : TraceThreeSites.B m (1-m-x) = TraceTwoSites.B m x := by
  unfold TraceThreeSites.B TraceTwoSites.B
  rw [show 1-m-(1-m-x) = x by omega,add_comm]

theorem pair_sum (z : List ℤ) (m c r : ℤ) :
    sel z 2 (TraceTwoSites.pairVal m c z.length r) =
      sel z 2 (fun _ => r) + sel z 2 (pair m c) -
      ((z.length:ℤ)-2) * sel z 2 (both (fee m c)) := by
  rw [← add_sel,← mul_sel,← sub_sel]
  apply congr_sel
  intro u hu
  obtain ⟨x,y,rfl⟩ := two_list hu
  simp only [TraceTwoSites.pairVal,pair,both,fee,alt,sub_zero,neg_sub]

theorem triple_sum (z : List ℤ) (m c : ℤ) :
    sel z 3 (TraceThreeSites.tripleVal m c) =
      sel z 3 (triple m c) + sel z 3 (fun _ => 4+16*(-c)) +
      ((z.length:ℤ)-2) * sel z 2 (both (fee m c)) := by
  rw [← incidence,← add_sel,← add_sel]
  apply congr_sel
  intro u hu
  obtain ⟨x,y,t,rfl⟩ := three_list hu
  simp only [TraceThreeSites.tripleVal,TraceThreeSites.H,triple,DenseOffset.raw,
    edges,fee,← sub_eq_add_neg,fee_reverse]
  unfold TraceThreeSites.B TraceTwoSites.B
  ring

theorem quad_sum (z : List ℤ) (m c : ℤ) :
    sel z 4 (value4 m c) = sel z 4 (fun _ => 16) - sel z 4 (quad m c) :=
  sub_sel z 4 (fun _ => 16) (quad m c)

/-- Cancellation of the pair corrections against all incident triples.
The three remaining terms beyond the potential are constant at fixed counts. -/
theorem normalized (xs : List Bool) (d : ℕ) (m c : ℤ)
    (hm : m = (xs.length:ℤ)-2*d-1) (hc : c = (xs.count true:ℤ)-1-d) :
    part 4 d xs 2 + part 4 d xs 3 + part 4 d xs 4 =
      value m c (sites xs) + sel (sites xs) 2 (fun _ => TraceTwoSites.constant xs d) +
      sel (sites xs) 3 (fun _ => 4+16*(-c)) + sel (sites xs) 4 (fun _ => 16) := by
  have p := pair_sum (sites xs) m c (TraceTwoSites.constant xs d)
  have t := triple_sum (sites xs) m c
  rw [sites_length] at p t
  rw [TraceTwoSites.second_sites,TraceThreeSites.third_sites,fourth_sites,
    ← hm,← hc,p,t,quad_sum,value]
  ring

/-- Exact ordinary volume gap at cutoff four for arbitrary nonempty centers
of equal length and weight, with no proper-radius or minority assumption. -/
theorem gap (xs ys : List Bool) (hn : 0 < xs.length)
    (hlen : xs.length = ys.length) (hw : xs.count true = ys.count true) (d : ℕ)
    (m c : ℤ) (hm : m = (xs.length:ℤ)-2*d-1) (hc : c = (xs.count true:ℤ)-1-d) :
    actual xs 4 d - actual ys 4 d = value m c (sites xs) - value m c (sites ys) := by
  have hz : xs.count false = ys.count false := by
    have := word_length_counts xs
    have := word_length_counts ys
    omega
  have const : TraceTwoSites.constant xs d = TraceTwoSites.constant ys d := by
    rw [TraceTwoSites.constant,TraceTwoSites.constant,hw,hz]
  have size : (sites xs).length = (sites ys).length := by rw [sites_length,sites_length,hw]
  have vx := normalized xs d m c hm hc
  have vy := normalized ys d m c (by omega) (by omega)
  rw [const,const_sel _ _ size 2,const_sel _ _ size 3,const_sel _ _ size 4] at vx
  rw [actual_gap_four xs ys hn hlen hw]
  linarith only [vx,vy]

end WangSorting.GradeValue
