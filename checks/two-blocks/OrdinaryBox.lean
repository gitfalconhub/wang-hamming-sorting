import BoxSign
import RunLift
import WangSorting.TraceBridge

/-! The specialized 2 by 2 products have the original binary-word
interpretation. The outer variable counts circular changes. The box sums
only the even degrees, which exhaust the circular change spectrum. -/
namespace WangSorting.OrdinaryBox

open Finset Polynomial WangSorting.BlockPolynomials WangSorting.RunLift
  WangSorting.RunDifferences WangSorting.BoxSign WangSorting.Flips WangEight.Words

variable {R : Type*} [CommRing R]

def mat (t z : R) : List Bool → M R
  | [] => unitM
  | b :: u => mul (step b t z) (mat t z u)

theorem mat_append (t z : R) (u v : List Bool) :
    mat t z (u++v) = mul (mat t z u) (mat t z v) := by
  induction u with
  | nil => simp only [List.nil_append,mat,unit_mul]
  | cons b u ih => rw [List.cons_append,mat,mat,ih,assoc]

theorem mat_replicate (t z : R) (n : ℕ) (b : Bool) :
    mat t z (List.replicate n b) = rp b t z n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,mat,ih,rp]

def matrix (x : M R) : Matrix (Fin 2) (Fin 2) R := !![x.p,x.q;x.r,x.s]

theorem matrix_mul (x y : M R) : matrix (mul x y) = matrix x * matrix y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix,mul,Matrix.mul_apply,Fin.sum_univ_two]

theorem matrix_step (t z : R) (b : Bool) : matrix (step b t z) = transfer b t z := by
  cases b <;> rfl

theorem matrix_mat (t z : R) (u : List Bool) :
    matrix (mat t z u) = (u.map (fun b => transfer b t z)).prod := by
  induction u with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix,mat,unitM]
  | cons b u ih =>
    rw [mat,matrix_mul,matrix_step,ih,List.map_cons,List.prod_cons]

theorem trace_mat (t z : R) (u : List Bool) :
    tr (mat t z u) = Matrix.trace (TraceBridge.product t z (asWord u)) := by
  rw [TraceBridge.product_asWord,← matrix_mat]
  change _ = ∑ i : Fin 2, matrix (mat t z u) i i
  rw [Fin.sum_univ_two]
  rfl

theorem box_sum {α : Type*} (k d : ℕ) (s : Finset α) (f : α → Poly) :
    box k d (∑ x ∈ s, f x) = ∑ x ∈ s, box k d (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [box]
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,box_add,ih]

theorem box_monomial (k d c h : ℕ) (hc : c % 2 = 0) :
    box k d ((X:Poly)^c * (C X)^h) =
      if c ≤ 2*k ∧ h ≤ d then 1 else 0 := by
  rw [box,← map_pow,mul_comm,C_mul_X_pow_eq_monomial]
  have inner (j : ℕ) : (∑ r ∈ range (d+1),
      ((monomial c (X^h : Polynomial ℤ)).coeff (2*j)).coeff r) =
      if c/2 = j ∧ h ≤ d then (1:ℤ) else 0 := by
    by_cases e : c = 2*j
    · rw [show c/2=j by omega,e]
      simp [coeff_X_pow]
    simp [coeff_monomial,e,show c/2 ≠ j by omega]
  simp_rw [inner]
  have cond : c ≤ 2*k ↔ c/2 ≤ k := by omega
  by_cases a : h ≤ d <;> simp [a,cond]

theorem volume (n : ℕ) (hn : 0 < n) (y : Word n) (k d : ℕ) :
    box k d (Matrix.trace (TraceBridge.product (X:Poly) (C X) y)) =
      (WangEight.Original.volume n (2*k) d y : ℤ) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [TraceBridge.trace_generating,box_sum,WangEight.Original.volume,card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro x _
    rw [box_monomial _ _ _ _ (marks_even x)]
    simp only [← marks_cutoff x (2*k) (by omega)]
    split_ifs <;> simp

/-- Exact extraction for every nonempty center and all natural radii,
including cutoffs larger than the number of available edges. -/
theorem ordinary (u : List Bool) (hn : 0 < u.length) (k d : ℕ) :
    BoxSign.box k d (tr (mat (X : BoxSign.Poly) (C X) u)) =
      (WangEight.Original.volume u.length (2*k) d (WangSorting.asWord u) : ℤ) := by
  rw [trace_mat]
  exact volume _ hn _ k d

end WangSorting.OrdinaryBox
