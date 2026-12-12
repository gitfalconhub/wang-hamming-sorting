import IntervalCone

/-! Two cumulative sums for the gap of the two boundary traces.
The outer variable is t and the coefficient variable is z. -/
namespace WangSorting.BoxSign

open Finset Polynomial WangSorting.IntervalCone
set_option maxHeartbeats 1200000

abbrev Poly := Polynomial (Polynomial ℤ)

noncomputable def box (k h : ℕ) (p : Poly) :=
  ∑ j ∈ range (k+1), ∑ d ∈ range (h+1), (p.coeff (2*j)).coeff d

theorem box_add (k h : ℕ) (p q : Poly) :
    box k h (p+q) = box k h p + box k h q := by
  simp only [box,coeff_add,sum_add_distrib]

theorem box_sub (k h : ℕ) (p q : Poly) :
    box k h (p-q) = box k h p - box k h q := by
  simp only [box,coeff_sub,sum_sub_distrib]

theorem inner (h : ℕ) (p : Polynomial ℤ) :
    (∑ d ∈ range (h+1), (p-X*p).coeff d) = p.coeff h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,ih,coeff_sub,coeff_X_mul]
    omega

theorem outer (k h : ℕ) (p : Poly) :
    (∑ j ∈ range (k+1), (((1-X^2)*p).coeff (2*j)).coeff h) =
      (p.coeff (2*k)).coeff h := by
  induction k with
  | zero =>
    simp only [mul_zero, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul']
    simp
  | succ k ih =>
    rw [sum_range_succ,ih,sub_mul,one_mul,coeff_sub,coeff_X_pow_mul',if_pos (by omega),
      show 2*(k+1)-2 = 2*k by omega, coeff_sub]
    omega

theorem telescope (k h : ℕ) (p : Poly) :
    box k h ((1-C (X:Polynomial ℤ))*(1-(X:Poly)^2)*p) =
      (p.coeff (2*k)).coeff h := by
  rw [mul_assoc,box,← outer]
  apply sum_congr rfl
  intro j _
  rw [sub_mul,one_mul,coeff_sub,coeff_C_mul]
  exact inner h _

theorem gap_coefficient (k h : ℕ) (p : Poly) :
    box k h ((1-C (X:Polynomial ℤ))^2*(1-(X:Poly)^2)*p) =
      (((1-C (X:Polynomial ℤ))*p).coeff (2*k)).coeff h := by
  rw [← telescope]
  congr 1
  ring

/-- A witness for twice the trace gap suffices. -/
theorem compare (n k h : ℕ) (a b : Poly) (radius : 2*h ≤ n)
    (w : ∃ p : Poly, 2*(a-b) = (1-C (X:Polynomial ℤ))^2*(1-(X:Poly)^2)*p ∧
      Pos X (C X) n p) : box k h b ≤ box k h a := by
  obtain ⟨p,hp,pos⟩ := w
  have e := congrArg (box k h) hp
  rw [two_mul,box_add,box_sub,gap_coefficient] at e
  have nonneg := coefficient_nonneg pos (2*k) h radius
  omega

/-- The same comparison without the factor two. -/
theorem compare_one (n k h : ℕ) (a b : Poly) (radius : 2*h ≤ n)
    (w : ∃ p : Poly, a-b = (1-C (X:Polynomial ℤ))^2*(1-(X:Poly)^2)*p ∧
      Pos X (C X) n p) : box k h b ≤ box k h a := by
  obtain ⟨p,hp,pos⟩ := w
  have e := congrArg (box k h) hp
  rw [box_sub,gap_coefficient] at e
  have nonneg := coefficient_nonneg pos (2*k) h radius
  omega

end WangSorting.BoxSign
