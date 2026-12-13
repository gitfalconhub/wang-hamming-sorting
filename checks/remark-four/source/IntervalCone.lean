import Mathlib.Tactic

/-! A cone of symmetric interval polynomials. The index is twice the
center in z. The variable t is independent and has index zero. -/
namespace WangSorting.IntervalCone

open Finset Polynomial
set_option maxHeartbeats 1500000
variable {R : Type*} [CommRing R]

def geom (z : R) (n : ℕ) : R := ∑ i ∈ range n, z^i

inductive Pos (t z : R) : ℕ → R → Prop
  | zero (n : ℕ) : Pos t z n 0
  | geom (n : ℕ) : Pos t z n (IntervalCone.geom z (n+1))
  | zed : Pos t z 2 z
  | tee : Pos t z 0 t
  | mul {n m : ℕ} {p q : R} : Pos t z n p → Pos t z m q → Pos t z (n+m) (p*q)
  | add {n : ℕ} {p q : R} : Pos t z n p → Pos t z n q → Pos t z n (p+q)

variable {t z : R}

theorem Pos.one : Pos t z 0 1 := by
  simpa [IntervalCone.geom] using (Pos.geom (t := t) (z := z) 0)

theorem geom_one (z : R) : geom z 1 = 1 := by simp [geom]

theorem geom_succ (z : R) (n : ℕ) : geom z (n+1) = geom z n + z^n := by
  exact sum_range_succ _ _

theorem geom_join (z : R) (n m : ℕ) :
    geom z (n+m) = geom z n + z^n * geom z m := by
  simp only [geom, sum_range_add, pow_add, mul_sum]

theorem geom_head (z : R) (n : ℕ) : geom z (n+1) = 1 + z * geom z n := by
  rw [Nat.add_comm n 1,geom_join,geom_one,pow_one]

theorem geom_delta (z : R) (n : ℕ) : (1-z)*geom z n = 1-z^n := by
  have h := geom_succ z n
  rw [geom_head] at h
  linear_combination -h

/-- Peeling one centered interval off the product leaves a smaller
centered product shifted by one. This works without division. -/
theorem geom_product (z : R) (n m : ℕ) :
    geom z (n+1) * geom z (m+1) =
      geom z (n+m+1) + z*(geom z n * geom z m) := by
  rw [show n+m+1=m+1+n by omega,geom_join z (m+1) n,geom_head z n,geom_succ z m,pow_succ]
  ring

/-- A normal form using only sums of translates of a single interval.
Within each sum the z centers agree, but t degrees need not agree. -/
inductive Rows (t z : R) : ℕ → R → Prop
  | zero (n : ℕ) : Rows t z n 0
  | atom (k a n : ℕ) : Rows t z (2*a+n) (t^k * z^a * geom z (n+1))
  | add {n : ℕ} {p q : R} : Rows t z n p → Rows t z n q → Rows t z n (p+q)

theorem two_intervals (k a n m : ℕ) :
    Rows t z (2*a+(n+m)) (t^k * z^a * (geom z (n+1)*geom z (m+1))) := by
  induction n generalizing a m with
  | zero =>
    rw [Nat.zero_add, geom_one, one_mul]
    exact Rows.atom k a m
  | succ n ih =>
    cases m with
    | zero =>
      rw [Nat.add_zero, geom_one, mul_one]
      exact Rows.atom k a (n+1)
    | succ m =>
      rw [geom_product, mul_add]
      refine Rows.add (Rows.atom k a (n+1+(m+1))) ?_
      rw [show 2*a+(n+1+(m+1)) = 2*(a+1)+(n+m) by omega,
        ← mul_assoc, mul_assoc (t^k), ← pow_succ]
      exact ih (a+1) m

theorem atom_times_rows (k a n : ℕ) {m : ℕ} {p : R} (hp : Rows t z m p) :
    Rows t z (2*a+n+m) (t^k * z^a * geom z (n+1) * p) := by
  induction hp with
  | zero m =>
    rw [mul_zero]
    exact Rows.zero _
  | atom j b r =>
    have e : t^k*z^a*geom z (n+1) * (t^j*z^b*geom z (r+1)) =
        t^(k+j)*z^(a+b)*(geom z (n+1)*geom z (r+1)) := by
      rw [pow_add,pow_add]
      ring
    rw [e,show 2*a+n+(2*b+r) = 2*(a+b)+(n+r) by omega]
    exact two_intervals _ _ _ _
  | add _ _ ih₁ ih₂ =>
    rw [mul_add]
    exact Rows.add ih₁ ih₂

theorem rows_mul {n m : ℕ} {p q : R} (hp : Rows t z n p) (hq : Rows t z m q) :
    Rows t z (n+m) (p*q) := by
  induction hp with
  | zero n =>
    rw [zero_mul]
    exact Rows.zero _
  | atom k a r => exact atom_times_rows _ _ _ hq
  | add _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact Rows.add ih₁ ih₂

theorem to_rows {n : ℕ} {p : R} (hp : Pos t z n p) : Rows t z n p := by
  induction hp with
  | zero n => exact Rows.zero n
  | geom n =>
    simpa only [pow_zero, one_mul, Nat.mul_zero, Nat.zero_add] using
      (Rows.atom (t:=t) (z:=z) 0 0 n)
  | zed =>
    simpa [geom_one] using (Rows.atom (t:=t) (z:=z) 0 1 0)
  | tee =>
    simpa [geom_one] using (Rows.atom (t:=t) (z:=z) 1 0 0)
  | mul _ _ ih₁ ih₂ => exact rows_mul ih₁ ih₂
  | add _ _ ih₁ ih₂ => exact Rows.add ih₁ ih₂

section Coefficients

/-- Only the left endpoint can contribute in the lower half. -/
theorem atom_coefficient (j a n k h : ℕ) (hh : 2*h ≤ 2*a+n) :
    0 ≤ (((1 - C (X : Polynomial ℤ)) *
      ((X : Polynomial (Polynomial ℤ))^j * (C (X : Polynomial ℤ))^a * geom (C (X : Polynomial ℤ)) (n+1))).coeff k).coeff h := by
  have e (t z : Polynomial (Polynomial ℤ)) :
      (1-z)*(t^j*z^a*geom z (n+1)) = t^j*(z^a-z^(a+(n+1))) := by
    rw [mul_comm (1-z),mul_assoc, mul_comm (geom z (n+1)), geom_delta, pow_add]
    ring
  rw [e, ← C_pow, ← C_pow, ← map_sub, coeff_X_pow_mul']
  have ne : h ≠ a + (n+1) := by omega
  by_cases r : j ≤ k
  · rw [if_pos r, coeff_C]
    by_cases eq : k-j = 0
    · rw [if_pos eq, coeff_sub, coeff_X_pow, coeff_X_pow, if_neg ne, sub_zero]
      split_ifs <;> omega
    rw [if_neg eq, coeff_zero]
  rw [if_neg r, coeff_zero]

theorem rows_coefficient {n : ℕ} {p : Polynomial (Polynomial ℤ)}
    (hp : Rows X (C X) n p) (k h : ℕ) (hh : 2*h ≤ n) :
    0 ≤ (((1 - C (X : Polynomial ℤ))*p).coeff k).coeff h := by
  induction hp with
  | zero n => simp
  | atom j a r => exact atom_coefficient j a r k h hh
  | add _ _ ih₁ ih₂ =>
    rw [mul_add,coeff_add,coeff_add]
    exact add_nonneg (ih₁ hh) (ih₂ hh)

/-- A positive expression of index n has nonnegative forward differences
through z degree floor(n/2), independently at each t degree. -/
theorem coefficient_nonneg {n : ℕ} {p : Polynomial (Polynomial ℤ)}
    (hp : Pos X (C X) n p) (k h : ℕ) (hh : 2*h ≤ n) :
    0 ≤ (((1 - C (X : Polynomial ℤ))*p).coeff k).coeff h :=
  rows_coefficient (to_rows hp) k h hh

end Coefficients

end WangSorting.IntervalCone
