import Mathlib.Tactic

namespace WangSorting.ExtraBlockBudget

/-- The refund beyond the first M already credited on old rank-two windows. -/
def refund (N m : ℤ) : ℤ :=
  if m = 0 then 0 else if m = 1 then 2 else N + m + 1

/-- Conditions on L sufficient to absorb marked optima for widths 0..3. -/
def allowance (N q L : ℤ) : Prop :=
  0 ≤ L ∧ 2*q-5 ≤ L ∧ (8-N)*q-15 ≤ L

theorem charge {N m Q U W A D S C q L : ℤ}
    (large : 4 ≤ N) (low : 0 ≤ m) (high : m ≤ 3)
    (nonneg : 0 ≤ A) (bound : A ≤ q) (pos : 0 ≤ W)
    (cap : allowance N q L)
    (aligned : U + W ≤ Q)
    (fixedSite : Q ≤ 4*D+4*A+W-5)
    (incidences : N*Q ≤ 4*S+4*U+(8-3*N)*W+3*N)
    (cost : C ≤ (N-1+m)*Q+2*U-refund N m*A) :
    C ≤ 4*S+5*U+3*N+4*m*D+L := by
  obtain ⟨l0,l1,l3⟩ := cap
  have n4 := mul_nonneg (sub_nonneg.mpr large) nonneg
  have w4 := mul_nonneg (sub_nonneg.mpr large) pos
  have a3 : (8-N)*A-15 ≤ L := by
    by_cases h : N ≤ 8
    · have := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr h)
      linarith
    · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by omega : 8 ≤ N)) nonneg
      linarith
  interval_cases m <;> norm_num [refund] at cost ⊢ <;> linarith

/-- In five or more blocks the baseline budget pays the marked allowance
even if all pairs of zero-run endpoints occur as optima. -/
theorem many_allowance {p N q : ℤ} (P : 3 ≤ p) (large : 5 ≤ N)
    (q0 : 0 ≤ q) (cap : 4*q ≤ p^2) :
    allowance N q (p*(p-1)*(2*p-7)/6+1) := by
  have h : (8-N)*q ≤ 3*q := by nlinarith
  have aux : 0 ≤ p*(p-1)*(2*p-7)+6 ∧
      6*(2*q-5) ≤ p*(p-1)*(2*p-7)+6 ∧
      6*(3*q-15) ≤ p*(p-1)*(2*p-7)+6 := by
    by_cases small : p ≤ 5
    · interval_cases p <;> norm_num at cap ⊢ <;> omega
    have t := pow_nonneg (show 0 ≤ p-6 by omega) 3
    have s := sq_nonneg (p-6)
    refine ⟨?_,?_,?_⟩ <;> linarith
  unfold allowance
  omega

theorem five_blocks {p N q U S T R C m D G : ℤ}
    (P : 3 ≤ p) (large : 5 ≤ N) (q0 : 0 ≤ q) (cap : 4*q ≤ p^2)
    (windows : 2*U ≤ p*(p-1))
    (triples : 6*T ≥ (p+1)*p*(p-1)+6*S+12*(N-2))
    (three : 3*R ≤ p*(p-1)*(p-2))
    (two : C ≤ 4*S+5*U+3*N+4*m*D+(p*(p-1)*(2*p-7)/6+1))
    (ledger : 4*T+4*m*D-R-C ≤ G) :
    allowance N q (p*(p-1)*(2*p-7)/6+1) ∧ 5*N-17 ≤ G ∧ 8 ≤ G := by
  have div : 6*(p*(p-1)*(2*p-7)/6) ≤ p*(p-1)*(2*p-7) := by omega
  exact ⟨many_allowance P large q0 cap, by linarith, by linarith⟩

def fee (q : ℤ) := max 0 (max (2*q-5) (4*q-15))

theorem four_allowance {N q : ℤ} (large : 4 ≤ N) (q0 : 0 ≤ q) :
    allowance N q (fee q) := by
  have h : (8-N)*q ≤ 4*q := by nlinarith
  unfold allowance fee
  omega

/-- Z is the product of the three cut widths, X the sum of pairwise products. -/
theorem four_blocks {p N q U S T R C m D G Z X : ℤ}
    (P : 3 ≤ p) (large : 4 ≤ N) (q0 : 0 ≤ q) (cap : 4*q ≤ p^2)
    (windows : 4*U ≤ (p+1)^2-4)
    (prod : 27*Z ≤ p^3) (pairs : 3*X ≤ p^2)
    (triples : 6*T ≥ (p+1)*p*(p-1)+6*(S+p+4+2*(N-4)))
    (three : 3*R ≤ p*(p-1)*(p-2)+3*(4*Z+X))
    (two : C ≤ 4*S+5*U+3*N+4*m*D+fee q)
    (ledger : 4*T+4*m*D-R-C ≤ G) :
    allowance N q (fee q) ∧ 5*N-12 ≤ G ∧ 8 ≤ G := by
  have numeric : p*(p-1)*(p-2)+6*p*(p-1)+12*p+12 -
      3*(5*U+4*Z+X+fee q) ≥ 24 := by
    unfold fee
    by_cases small : p ≤ 6
    · interval_cases p <;> norm_num at cap windows prod pairs ⊢ <;> omega
    have t := pow_nonneg (show 0 ≤ p-7 by omega) 3
    have s := sq_nonneg (p-7)
    have l : max 0 (max (2*q-5) (4*q-15)) ≤ p^2-15 := by
      have : 49 ≤ p^2 := by nlinarith
      omega
    linarith
  exact ⟨four_allowance large q0, by linarith, by linarith⟩

/-- With at least six distinct nonunit runs in order 010, their span
reduces the sum of the four possible cut widths to at most p-2. -/
theorem three_charge {p N m Q U W A D S C : ℤ}
    (large : 6 ≤ N) (low : 0 ≤ m) (high : m ≤ 3)
    (nonneg : 0 ≤ A) (bound : 4*A ≤ p^2) (pos : 0 ≤ W)
    (aligned : U + W ≤ Q)
    (fixedSite : Q ≤ 4*D+4*A+W-1)
    (incidences : N*Q ≤ 4*S+4*U+(8-3*N)*W+3*N)
    (cost : C ≤ (N-1+m)*Q+2*U-refund N m*A) (P : 6 ≤ p) :
    2*C ≤ 2*(4*S+5*U+3*N+4*m*D)+p^2-2 := by
  have n6 := mul_nonneg (sub_nonneg.mpr large) nonneg
  have w6 := mul_nonneg (sub_nonneg.mpr large) pos
  have sq : 36 ≤ p^2 := by nlinarith
  interval_cases m <;> norm_num [refund] at cost ⊢ <;> linarith

theorem three_blocks {p N U S T R C m D G Z X : ℤ}
    (P : 6 ≤ p) (large : 6 ≤ N)
    (windows : 4*U ≤ (p-2)^2-4)
    (prod : 27*Z ≤ (p-2)^3) (pairs : 2*X ≤ (p-2)^2)
    (triples : 6*T ≥ (p+1)*p*(p-1)+6*(S+N-1))
    (three : 3*R ≤ p*(p-1)*(p-2)+3*(4*Z+X))
    (two : 2*C ≤ 2*(4*S+5*U+3*N+4*m*D)+p^2-2)
    (ledger : 4*T+4*m*D-R-C ≤ G) :
    N + 47 ≤ G ∧ 53 ≤ G := by
  have t := pow_nonneg (show 0 ≤ p-6 by omega) 3
  have s := sq_nonneg (p-6)
  have h : N + 46 < G := by linarith
  omega

theorem span {p f u h t v w L : ℤ}
    (runs : 6 ≤ L) (occupied : L ≤ (u-f+1)+(t-h+1)+(w-v+1))
    (order : f ≤ u ∧ u < h ∧ h ≤ t ∧ t ≤ v ∧ v ≤ w)
    (ends : 1 ≤ f ∧ w < p) :
    (h-u)+(v-t+1)+(p-w)+f ≤ p-2 ∧ 6 ≤ p := by omega

end WangSorting.ExtraBlockBudget
