import Mathlib.Tactic

namespace WangSorting.OrderedZerosBudget

def triple (n : ℤ) := n*(n-1)*(n-2)

theorem costs {N m C Q U W V s S delta J : ℤ}
    (large : 6 ≤ N) (V0 : 0 ≤ V)
    (incidence : N*U+(N-1)*W+(N-2)*V+N+22+6*(s-2) ≤ S)
    (motion : Q ≤ 4*U+4*W+V+2)
    (mark : m*Q ≤ 4*m*delta+W+6)
    (first : J ≤ W+2*U)
    (fee : C ≤ (N-1+m)*Q+2*J+3*U) :
    C ≤ 4*S+4*m*delta+3*U+3*W-96-24*(s-2) := by
  have bound := mul_le_mul_of_nonneg_left motion (show 0 ≤ N-1 by omega)
  have slack := mul_nonneg (show 0 ≤ 3*N-7 by omega) V0
  linarith

theorem quadratic {s U : ℤ} (large : 2 ≤ s) (lo : s-1 ≤ U)
    (hi : 4*U ≤ s^2) :
    219 ≤ -s^3+9*s^2+13*s+144 + U*(2*s^2-12*s+41-4*U) := by
  let F := fun u : ℤ => -s^3+9*s^2+13*s+144 + u*(2*s^2-12*s+41-4*u)
  have first : 219 ≤ F (s-1) := by
    dsimp only [F]
    have := mul_nonneg (show 0 ≤ s-2 by omega) (show 0 ≤ s^2-7*s+60 by
      nlinarith [sq_nonneg (2*s-7)])
    linarith
  have last : 4*219 ≤ s^4-16*s^3+77*s^2+52*s+576 := by
    by_cases low : s ≤ 3
    · interval_cases s <;> norm_num
    have sq := sq_nonneg (s*(s-8))
    have := sq_nonneg (s-4)
    linarith
  by_cases pos : 0 ≤ 2*s^2-12*s+41-4*U-4*(s-1)
  · have h := mul_nonneg (sub_nonneg.mpr lo) pos
    dsimp only [F] at first
    linarith
  · have h := mul_nonneg (sub_nonneg.mpr hi)
      (show 0 ≤ s^2+4*U-(2*s^2-12*s+41) by omega)
    linarith

theorem base {a b q : ℤ} (left : 1 ≤ a) (right : 1 ≤ b) (q0 : 0 ≤ q) :
    let s := a+b
    let p := s+5+q
    6*73 ≤ 2*triple p-6*p*(p-1)-30*(a*b)-18*(s+b*q)+576+144*(s-2)
      -4*(triple (s+1)-6*a*b)+4*(triple (a-1)*b+triple (b-1)*a)
      -24*s*(2*q+5)-12*q*(q-1) := by
  have quad := quadratic (s:=a+b) (U:=a*b) (by omega)
    (by nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ b-1 by omega)])
    (by nlinarith [sq_nonneg (a-b)])
  have coeff : 0 ≤ 3*(a+b)^2-6*(a+b)+26-9*b := by
    nlinarith [sq_nonneg (2*(a+b)-5)]
  have l := mul_nonneg q0 coeff
  have s2 := mul_nonneg (sq_nonneg q) (show 0 ≤ a+b+1 by omega)
  have s3 := pow_nonneg q0 3
  dsimp only [triple]
  linarith

/-- Combine the signed count, the rank-three estimate and the additional
four-change candidates at the lower edge of the slab. -/
theorem margin {a b p q N m J A U W D Z S T delta C R F G : ℤ}
    (left : 1 ≤ a) (order : a ≤ b) (q0 : 0 ≤ q) (sz : p=a+b+5+q)
    (large : 6 ≤ N) (pairs : 2*D=p*(p-1)) (opt : U=a*b)
    (one : W ≤ a+b+b*q)
    (gaps : J ≤ A+2*q+5) (convex : 2*A ≤ q*(q-1)) (noneg : 0 ≤ A)
    (maxima : 6*Z=triple (a+b+1)-6*U+6*(a+b)*J)
    (trips : 6*T=triple (p+1)+6*S)
    (two : C ≤ 4*S+4*m*delta+3*U+3*W-96-24*(a+b-2))
    (three : 3*R ≤ triple p+12*Z+18*D+6*U)
    (four : 6*F ≥ 4*(triple (a-1)*b+triple (b-1)*a+6*U*A))
    (ledger : 4*T+4*m*delta-C-R+F ≤ G) :
    73 ≤ G ∧ 6 ≤ N := by
  have bound := base left (by omega : 1 ≤ b) q0
  dsimp only at bound
  have aux := mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ b-1 by omega)
  have h := mul_nonneg aux noneg
  have c := mul_le_mul_of_nonneg_left gaps (show 0 ≤ a+b by omega)
  subst p U
  unfold triple at *
  exact ⟨by linarith,large⟩

end WangSorting.OrderedZerosBudget
