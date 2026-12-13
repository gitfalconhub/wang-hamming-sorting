import PathSums
import WangSorting.TraceBridge

/-! This module links the polynomial difference to WangEight.Original.volume
from the public sorting project. It uses the existing path enumeration in
WangSorting.TraceBridge, with the variables interchanged. -/
noncomputable section
namespace Wang.OriginalCertificate
open Polynomial Finset Wang.TraceSpecialization Wang.WordEncoding
  Wang.UniversalGap Wang.PathFormula Wang.PathSums WangSorting
  WangSorting.TraceBridge WangSorting.RunDifferences WangEight.Words
variable {S : Type*} [CommRing S]

def cross (x : S) : Mat₂ S := !![1,x;x,1]

def diagBit (z : S) (b : Bool) : Mat₂ S :=
  if b then !![z,0;0,1] else !![1,0;0,z]

theorem letters (x z : S) (b : Bool) :
    (if b then (pathB z x).transpose else (pathA z x).transpose) =
        diagBit z b * cross x ∧
    transfer b x z = cross x * diagBit z b := by
  cases b <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [cross, diagBit, transfer, pathA, pathB, Matrix.mul_apply, Fin.sum_univ_two,
      mul_comm]

theorem move_cross (x z : S) (ys : List Bool) :
    cross x * word (pathA z x).transpose (pathB z x).transpose ys =
      (ys.map (fun b => transfer b x z)).prod * cross x := by
  induction ys with
  | nil => simp [word]
  | cons b ys ih =>
    rw [word, (letters x z b).1, List.map_cons, List.prod_cons, (letters x z b).2,
      mul_assoc (diagBit z b), ih]
    simp only [mul_assoc]

theorem trace_convention (x z : S) (ys : List Bool) :
    (word (pathA z x).transpose (pathB z x).transpose ys).trace =
      Matrix.trace (product x z (asWord ys)) := by
  rw [product_asWord]
  cases ys with
  | nil => simp [word]
  | cons b ys =>
    rw [word, (letters x z b).1, List.map_cons, List.prod_cons, (letters x z b).2,
      mul_assoc (diagBit z b), move_cross, ← mul_assoc, Matrix.trace_mul_comm _ (cross x),
      ← mul_assoc]

theorem cumulative (Y : Enumerator) (k h : ℕ) :
    upto (upto Y k) h = box h k Y := by
  simp only [upto, box_apply, finsetSum_coeff]
  rw [sum_comm]

theorem flip_box {n : ℕ} (y : Word (n+1)) (k h : ℕ) :
    box h k (Matrix.trace (product (X : Enumerator) (C X) y)) =
      box k h (polynomial y) := by
  rw [polynomial, trace_generating, trace_generating, map_sum, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm, box_term, box_term]
  simp only [and_comm]

theorem original_eq (ys : List Bool) (hn : 0 < ys.length) (k h : ℕ) (hk : k%2=0) :
    Wang.PathSums.volume ys k h =
      (WangEight.Original.volume ys.length k h (asWord ys) : ℤ) := by
  have all {n : ℕ} (hp : 0 < n) (y : Word n) :
      box h k (Matrix.trace (product (X : Enumerator) (C X) y)) =
        (WangEight.Original.volume n k h y : ℤ) := by
    cases n with
    | zero => omega
    | succ n => rw [flip_box, even_volume_from_trace y k h hk]
  rw [Wang.PathSums.volume, paths, cumulative, trace_convention, all hn]

/-- For each nonempty list and even cutoff 2b+2 at every radius, the exact
integer difference of the original counts is a single first difference.
No positivity hypothesis is assumed or proved here. -/
theorem original_difference (ys : List Bool) (hn : 0 < ys.length) (b h : ℕ) :
    (WangEight.Original.volume (sorted ys).length (2*b+2) h (asWord (sorted ys)) : ℤ) -
    (WangEight.Original.volume ys.length (2*b+2) h (asWord ys) : ℤ) =
      ((1-X) * certificate ys b).coeff h := by
  have hs : 0 < (sorted ys).length := by rw [(sorted_perm ys).length_eq]; exact hn
  have he : (2*b+2)%2=0 := by omega
  rw [← original_eq _ hs _ _ he, ← original_eq _ hn _ _ he, difference]

theorem original_iff (ys : List Bool) (hn : 0 < ys.length) (b h : ℕ) :
    WangEight.Original.volume ys.length (2*b+2) h (asWord ys) ≤
      WangEight.Original.volume (sorted ys).length (2*b+2) h (asWord (sorted ys)) ↔
      0 ≤ ((1-X) * certificate ys b).coeff h := by
  rw [← original_difference ys hn b h, sub_nonneg, Int.ofNat_le]

#print axioms original_iff
#print axioms trace_convention
#print axioms cumulative
#print axioms flip_box
#print axioms original_eq
#print axioms original_difference
end Wang.OriginalCertificate
