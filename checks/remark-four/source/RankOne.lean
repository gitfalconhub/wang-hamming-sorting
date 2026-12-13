import LaurentSign

/-! The rank-one endpoint of the cyclic induction. At x=z-1 the two row
sums of a slot are z^a and the difference of its two rows is (-1,1).
At x=0 the slot interchanges the two coordinate axes, with one scaled.
All arguments work for slots of length zero. -/
namespace Wang.RankOne
open WangSorting.IntervalCone Polynomial

variable {S : Type*} [CommRing S]

def base (z x : S) (a : ℕ) : Matrix (Fin 2) (Fin 2) S :=
  !![x * geom z a, 1; z^a, 0]

def chain (z x : S) (l : List ℕ) : Matrix (Fin 2) (Fin 2) S :=
  (l.map (base z x)).prod

theorem chain_cons (z x : S) (a : ℕ) (l : List ℕ) :
    chain z x (a :: l) = base z x a * chain z x l := by
  simp [chain]

private theorem tr (Y : Matrix (Fin 2) (Fin 2) S) :
    Y.trace = Y 0 0 + Y 1 1 := by
  simp [Matrix.trace, Fin.sum_univ_two]

private theorem delta (z : S) (a : ℕ) :
    (z-1)*geom z a = z^a-1 := by
  rw [show z-1 = -(1-z) by ring, neg_mul, geom_delta]
  ring

private theorem row_step (z : S) (a : ℕ) (Y : Matrix (Fin 2) (Fin 2) S)
    (r d : S) (h₀ : Y 0 0 + Y 0 1 = r) (h₁ : Y 1 0 + Y 1 1 = r)
    (hd : Y 0 0 - Y 1 0 = d) :
    let M := base z (z-1) a * Y
    M 0 0 + M 0 1 = z^a*r ∧ M 1 0 + M 1 1 = z^a*r ∧
    M 0 0 - M 1 0 = d*(-1) := by
  simp [base, Matrix.mul_apply, Fin.sum_univ_two, delta]
  constructor
  · linear_combination (z^a - 1)*h₀ + h₁
  constructor
  · linear_combination z^a*h₀
  · linear_combination -hd

theorem row_data (z : S) (l : List ℕ) :
    let M := chain z (z-1) l
    M 0 0 + M 0 1 = z^l.sum ∧ M 1 0 + M 1 1 = z^l.sum ∧
    M 0 0 - M 1 0 = (-1 : S)^l.length := by
  induction l with
  | nil => simp [chain]
  | cons a l ih =>
    obtain ⟨h₀,h₁,hd⟩ := ih
    rw [chain_cons, List.sum_cons, List.length_cons, pow_add, pow_succ]
    exact row_step z a _ _ _ h₀ h₁ hd

theorem special_trace (z : S) (l : List ℕ) :
    (chain z (z-1) l).trace = z^l.sum + (-1 : S)^l.length := by
  obtain ⟨_,h₁,hd⟩ := row_data z l
  rw [tr]
  linear_combination h₁ + hd

theorem zero_parity (z : S) (l : List ℕ) :
    let M := chain z 0 l
    (l.length % 2 = 0 → M 0 1 = 0 ∧ M 1 0 = 0) ∧
    (l.length % 2 = 1 → M 0 0 = 0 ∧ M 1 1 = 0) := by
  induction l with
  | nil => simp [chain]
  | cons a l ih =>
    obtain ⟨he,ho⟩ := ih
    have top (j : Fin 2) : chain z 0 (a :: l) 0 j = chain z 0 l 1 j := by
      rw [chain_cons]
      simp [base, Matrix.mul_apply, Fin.sum_univ_two]
    have bot (j : Fin 2) : chain z 0 (a :: l) 1 j = z^a * chain z 0 l 0 j := by
      rw [chain_cons]
      simp [base, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [List.length_cons, top, bot]
    constructor
    · intro h
      obtain ⟨h₀,h₁⟩ := ho (by omega)
      rw [h₀,h₁,mul_zero]
      exact ⟨rfl,rfl⟩
    · intro h
      obtain ⟨h₀,h₁⟩ := he (by omega)
      rw [h₀,h₁,mul_zero]
      exact ⟨rfl,rfl⟩

private theorem eval_base (z x : S) (a : ℕ) (i j : Fin 2) :
    (base (C z) X a i j).eval x = base z x a i j := by
  have hg : geom (C z) a = C (geom z a) := by
    induction a with
    | zero => simp [geom]
    | succ a ih => rw [geom_succ, geom_succ, ih, map_add, map_pow]
  fin_cases i <;> fin_cases j <;> simp [base, hg]
  all_goals ring

theorem eval_chain (z x : S) (l : List ℕ) (i j : Fin 2) :
    (chain (C z) X l i j).eval x = chain z x l i j := by
  induction l generalizing i j with
  | nil => by_cases h : i=j <;> simp [chain, h]
  | cons a l ih =>
    rw [chain_cons, chain_cons]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, eval_add, eval_mul, eval_base, ih]

theorem trace_eval (z x : S) (l : List ℕ) :
    (chain (C z) X l).trace.eval x = (chain z x l).trace := by
  rw [tr,tr,eval_add,eval_chain,eval_chain]

theorem rank_one (z : S) (l : List ℕ) (ho : l.length % 2 = 1)
    (hn : z-1 ≠ 0) [IsDomain S] :
    Wang.TraceTail.tail (z-1) 1 (Matrix.trace ((l.map (base (C z) X)).prod)) =
      geom z l.sum := by
  let P := (chain (C z) X l).trace
  have hc : P.coeff 0 = 0 := by
    have e := congrArg (Polynomial.eval (0:S)) (X_mul_divX_add P)
    rw [eval_add,eval_mul,eval_X,zero_mul,zero_add,eval_C] at e
    rw [e]
    unfold P
    obtain ⟨h₀,h₁⟩ := (zero_parity z l).2 ho
    rw [trace_eval,tr,h₀,h₁,zero_add]
  have hp : P.eval (z-1) = z^l.sum-1 := by
    have odd : (-1:S)^l.length = -1 := by
      rw [show l.length = 2*(l.length/2)+1 by omega, pow_succ, pow_mul]
      simp
    unfold P
    rw [trace_eval,special_trace,odd,sub_eq_add_neg]
  have ht := Wang.TraceTail.tail_step (z-1) 0 P
  change P.eval (z-1) = (z-1)*Wang.TraceTail.tail (z-1) 1 P + P.coeff 0 at ht
  rw [hc,add_zero,hp] at ht
  apply mul_left_cancel₀ hn
  exact ht.symm.trans (delta z l.sum).symm

#print axioms row_data
#print axioms special_trace
#print axioms zero_parity
#print axioms eval_chain
#print axioms trace_eval
#print axioms rank_one

end Wang.RankOne
