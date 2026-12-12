import Mathlib.Tactic

namespace WangSorting.OrderedMiddleBudget

/-- The independent span bonuses together contribute at least three.
The remaining terms count triples from pairs or triples of extra sites. -/
theorem triple_budget {a b X Y L N P : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (x : 1 ≤ X) (y : 1 ≤ Y) (l : 1 ≤ L)
    (many : 6 ≤ N) (size : N = X+Y+L)
    (trips : X*L*b + Y*L*a + X*Y*(a+b-1) + X*Y*L + 3 ≤ P) :
    (4*(a+b)+3)*(N-1)+9 ≤ 4*P := by
  have A : 0 ≤ (X-1)*(b-1) := by exact mul_nonneg (by omega) (by omega)
  have B : 0 ≤ (Y-1)*(a-1) := by exact mul_nonneg (by omega) (by omega)
  have C : 0 ≤ (X-1)*(L-1)*(b+1) := by
    exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have D : 0 ≤ (Y-1)*(L-1)*(a+1) := by
    exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have E : 0 ≤ (X-1)*(Y-1)*(a+b-1+L) := by
    exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  subst N
  linarith

theorem costs {N m C Q U W V s D S P delta J : ℤ}
    (large : 6 ≤ N) (V0 : 0 ≤ V)
    (incidence : N*U+(N-1)*W+(N-2)*V ≤ S)
    (trips : (4*s+3)*(N-1)+9 ≤ 4*P)
    (motion : Q ≤ 4*U+4*W+V+4*s+3)
    (mark : m*Q ≤ 4*m*delta+W)
    (first : J ≤ W+2*U+s)
    (fee : C ≤ (N-1+m)*Q+2*J+3*U+D) :
    C ≤ 4*S+4*P+4*m*delta+3*U+3*W+2*s+D-9 := by
  have bound := mul_le_mul_of_nonneg_left motion (show 0 ≤ N-1 by omega)
  have slack := mul_nonneg (show 0 ≤ 3*N-7 by omega) V0
  linarith

theorem span_cubic {a b s t q : ℤ} (sdef : s=a+b) (s0 : 0 ≤ s)
    (t0 : 0 ≤ t) (span : s+t ≤ q) :
    27*t*(a*b) ≤ q^3 ∧ t*s+4*(a*b) ≤ q^2 := by
  have gap : 4*(a*b) ≤ s^2 := by rw [sdef]; nlinarith [sq_nonneg (a-b)]
  have mono : (s+t)^3 ≤ q^3 := pow_le_pow_left₀ (by omega) span 3
  have aux := mul_nonneg (sq_nonneg (s-2*t)) (show 0 ≤ 4*s+t by omega)
  have aux2 := mul_le_mul_of_nonneg_left gap t0
  have mono2 : (s+t)^2 ≤ q^2 := pow_le_pow_left₀ (by omega) span 2
  constructor
  · linarith
  · linarith [mul_nonneg t0 (show 0 ≤ s+t by omega)]

/-- The geometric count hypotheses apply at one width. The cost C
already includes the grouped endpoint if the new weight is d+1. -/
theorem ordered_margin {p a b t m T D U W C R S P delta G : ℤ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (t0 : 0 ≤ t)
    (span : a+b+t ≤ p-3)
    (opt : U=a*b) (aligned : U+W ≤ D)
    (pairs : 2*D=p*(p-1))
    (trips : 6*T ≥ (p+1)*p*(p-1)+6*(S+P))
    (two : C ≤ 4*S+4*P+4*m*delta+3*U+3*W+2*(a+b)+D-9)
    (three : 3*R ≤ p*(p-1)*(p-2)+3*(4*t*U+t*(a+b)+4*U))
    (ledger : 4*T+4*m*delta-C-R ≤ G) :
    20 ≤ G := by
  obtain ⟨cubic,square⟩ := span_cubic (a:=a) (b:=b) rfl (by omega) t0 span
  have aux := pow_nonneg (show 0 ≤ p-5 by omega) 3
  have sq := sq_nonneg (p-5)
  subst U
  have strict : 19 < G := by linarith
  omega

end WangSorting.OrderedMiddleBudget
