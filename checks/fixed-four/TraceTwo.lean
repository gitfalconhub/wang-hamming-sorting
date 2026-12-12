import TraceFour

/-! Grade two without negative powers. On each arc the unmarked matrix
commutes with A. In the trace, replacing the pair of swaps by an adjugate
leaves just a product of two diagonal differences. -/

namespace WangSorting.TraceTwo
open Polynomial Finset WangSorting.TraceWords WangSorting.TraceBridge
  WangSorting.TraceFour WangSorting.RunDifferences
set_option maxHeartbeats 2600000

section Matrices
variable {R : Type*} [CommRing R] (t q : R)

def dual (M : Mat R) : Mat R := !![M 1 1, -M 0 1; -M 1 0, M 0 0]

def diff (M : Mat R) := M 0 0 - M 1 1

theorem dual_mul (M N : Mat R) : dual (M * N) = dual N * dual M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dual, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem dual_pow (M : Mat R) (n : ℕ) : dual (M^n) = (dual M)^n := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dual]
  | succ n ih => rw [pow_succ,dual_mul,ih,pow_succ']

theorem dual_basis (a b : ℕ) : dual (basis t q a b) = basis t q b a := by
  have e : dual (transfer false t q) = adj t q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dual,adj,transfer]
  have f : dual (adj t q) = transfer false t q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dual,adj,transfer]
  rw [basis,basis,dual_mul,dual_pow,dual_pow,e,f]

theorem basis_mul (a b c d : ℕ) :
    basis t q a b * basis t q c d = basis t q (a+c) (b+d) := by
  unfold basis
  rw [pow_add,pow_add,mul_assoc,← mul_assoc ((adj t q)^b),
    (((commute_adj t q).symm.pow_left b).pow_right c).eq]
  simp only [mul_assoc]

theorem comm_basis (a b : ℕ) : Commute (transfer false t q) (basis t q a b) :=
  ((Commute.refl _).pow_right a).mul_right ((commute_adj t q).pow_right b)

theorem entry_relation (M : Mat R) (h : Commute (transfer false t q) M) :
    (1-q)*M 1 0 = t*diff M ∧ (1-q)*M 0 1 = q*t*diff M := by
  have e := congrArg (fun P : Mat R => P 1 0) h.eq
  have f := congrArg (fun P : Mat R => P 0 1) h.eq
  simp [Matrix.mul_apply,Fin.sum_univ_two,transfer] at e f
  unfold diff
  constructor
  · linear_combination -e
  · linear_combination f

theorem swaps (M N : Mat R)
    (h : Commute (transfer false t q) M) (k : Commute (transfer false t q) N) :
    (1-q)^2 * Matrix.trace (marked q * M * marked q * N) =
      (1+q)^2 * ((1-q)^2 * Matrix.trace (dual M * N) +
        t^2 * (1+q)^2 * diff M * diff N) := by
  have tr (P : Mat R) : Matrix.trace P = P 0 0 + P 1 1 := Fin.sum_univ_two _
  have f : Matrix.trace (marked q * M * marked q * N) =
      (1+q)^2 * (Matrix.trace (dual M * N) + (M 1 0 + M 0 1)*(N 1 0 + N 0 1)) := by
    rw [tr,tr]
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    simp [marked,dual]
    ring
  have g (P : Mat R) (hp : Commute (transfer false t q) P) :
      (1-q)*(P 1 0 + P 0 1) = t*(1+q)*diff P := by
    rw [mul_add,(entry_relation t q P hp).1,(entry_relation t q P hp).2]
    ring
  rw [f,show t^2 * (1+q)^2 * diff M * diff N =
    (t*(1+q)*diff M)*(t*(1+q)*diff N) by ring,← g M h,← g N k]
  ring

theorem swaps_basis (a b c d : ℕ) :
    (1-q)^2 * Matrix.trace (marked q * basis t q a b * marked q * basis t q c d) =
      (1+q)^2 * ((1-q)^2 * Matrix.trace (basis t q (b+c) (a+d)) +
        t^2 * (1+q)^2 * diff (basis t q a b) * diff (basis t q c d)) := by
  rw [swaps t q _ _ (comm_basis _ _ _ _) (comm_basis _ _ _ _),
    dual_basis,basis_mul]

theorem two_steps (n : ℕ) :
    Matrix.trace ((transfer false t q)^(n+2)) =
      (1+q) * Matrix.trace ((transfer false t q)^(n+1)) -
      q*(1-t^2) * Matrix.trace ((transfer false t q)^n) := by
  have e : (transfer false t q)^2 =
      (1+q) • transfer false t q - (q*(1-t^2)) • (1 : Mat R) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two,transfer] <;> ring
  rw [pow_add,e,pow_succ (transfer false t q) n,mul_sub,mul_smul_comm,mul_smul_comm,mul_one,
    Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]

theorem trace_power (n : ℕ) :
    ∃ e : R, (1-q)*Matrix.trace ((transfer false t q)^n) =
      (1-q)*(1+q^n)+t^2*(n:R)*(q-q^n)+t^4*e := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨0, ?_⟩
    simp [Matrix.trace]
    ring
  | one =>
    refine ⟨0, ?_⟩
    simp [Matrix.trace,Fin.sum_univ_two,transfer]
  | more n ih jh =>
    obtain ⟨e, eqe⟩ := ih
    obtain ⟨f, eqf⟩ := jh
    refine ⟨(1+q)*f-q*(1-t^2)*e+q*(n:R)*(q-q^n), ?_⟩
    rw [two_steps,mul_sub,mul_left_comm (1-q) (1+q),mul_left_comm (1-q) (q*(1-t^2)),
      eqe,eqf,pow_add,pow_succ]
    push_cast
    ring

def diagTerm (g h : ℕ) := q^h * ((g:R)*q-(h:R)) + q^g * ((h:R)*q-(g:R))

theorem trace_basis (g h : ℕ) :
    ∃ e : R, (1-q) * Matrix.trace (basis t q g h) =
      (1-q)*(q^h+q^g)+t^2*diagTerm q g h+t^4*e := by
  induction g generalizing h with
  | zero =>
    obtain ⟨e,he⟩ := trace_power t q h
    have tr (P : Mat R) : Matrix.trace (dual P) = Matrix.trace P := by
      change (∑ i : Fin 2, dual P i i) = (∑ i : Fin 2, P i i)
      simp [Fin.sum_univ_two,dual,add_comm]
    refine ⟨e, ?_⟩
    rw [← dual_basis,tr,basis,pow_zero,mul_one,he]
    simp only [diagTerm,Nat.cast_zero,pow_zero]
    ring
  | succ g ih =>
    cases h with
    | zero =>
      obtain ⟨e,he⟩ := trace_power t q (g+1)
      refine ⟨e, ?_⟩
      rw [basis,pow_zero,mul_one,he]
      simp only [diagTerm,Nat.cast_zero,pow_zero]
      ring
    | succ h =>
      obtain ⟨e,he⟩ := ih h
      have mul : basis t q 1 1 = (q*(1-t^2)) • (1 : Mat R) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [basis,transfer,adj,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
      refine ⟨q*(1-t^2)*e-q*diagTerm q g h, ?_⟩
      rw [← basis_mul,mul,mul_smul_comm,mul_one,Matrix.trace_smul,smul_eq_mul,
        mul_left_comm (1-q) (q*(1-t^2)),he]
      simp only [diagTerm,Nat.cast_succ,pow_succ]
      ring

end Matrices

section MatrixMask
variable {R : Type*} [CommRing R] (t q : R)

theorem mass_prefix (xs : List Bool) (cs : Mask) :
    mass t q (xs.map some ++ cs) =
      basis t q (xs.count false) (xs.count true) * mass t q cs := by
  rw [← grade_zero]
  induction xs with
  | nil => simp [grade]
  | cons b xs ih => cases b <;> simp [mass,grade,ih,mul_assoc]

theorem trace_split (x y z : List Bool) :
    Matrix.trace (mass t q (x.map some ++ none :: (y.map some ++ none :: z.map some))) =
    Matrix.trace (marked q * basis t q (y.count false) (y.count true) * marked q *
      basis t q (z.count false+x.count false) (z.count true+x.count true)) := by
  have e : mass t q (z.map some) = basis t q (z.count false) (z.count true) := by
    simpa [mass] using mass_prefix t q z []
  rw [mass_prefix,mass,mass_prefix,mass,e,Matrix.trace_mul_comm,← basis_mul]
  simp only [mul_assoc]

end MatrixMask

theorem split_first (cs : Mask) (h : 0 < cs.count none) :
    ∃ (xs : List Bool) (ds : Mask), cs = xs.map some ++ none :: ds := by
  induction cs with
  | nil => simp at h
  | cons a cs ih =>
    cases a with
    | none => exact ⟨[],cs,rfl⟩
    | some b =>
      obtain ⟨xs,ds,he⟩ := ih (by simpa using h)
      exact ⟨b::xs,ds,by simp [he]⟩

theorem no_mark (cs : Mask) (h : cs.count none = 0) : ∃ xs : List Bool, cs = xs.map some := by
  induction cs with
  | nil => exact ⟨[],rfl⟩
  | cons a cs ih =>
    cases a with
    | none => simp at h
    | some b =>
      obtain ⟨xs,e⟩ := ih (by simpa using h)
      exact ⟨b::xs,by simp [e]⟩

theorem unmarked_count (xs : List Bool) : (xs.map some).count none = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem split_two (cs : Mask) (h : cs.count none = 2) :
    ∃ x y z : List Bool, cs = x.map some ++ none :: (y.map some ++ none :: z.map some) := by
  obtain ⟨x,ds,rfl⟩ := split_first cs (by omega)
  simp [unmarked_count] at h
  obtain ⟨y,es,rfl⟩ := split_first ds (by omega)
  simp [unmarked_count] at h
  obtain ⟨z,rfl⟩ := no_mark es (by omega)
  exact ⟨x,y,z,rfl⟩

theorem cost_split (xs : List Bool) (cs : Mask) (b : Bool) :
    cost b (xs.map some ++ cs) = xs.count (!b) + cost b cs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases b <;> cases a <;> simp [cost] at ih ⊢ <;> omega

noncomputable section
theorem evT_zero : ev T = 0 := by simp [T,ev]
theorem evX_self : ev X = X := by simp [ev]

theorem diff_eval (a b : ℕ) :
    ev (diff (basis T (X : Enumerator) a b)) = X^b - X^a := by
  have e : ev (basis T (X : Enumerator) a b 0 0) = X^b ∧
      ev (basis T (X : Enumerator) a b 1 1) = X^a := by
    induction a with
    | zero =>
      induction b with
      | zero => simp [basis]
      | succ b ih =>
        simp only [basis,pow_zero,one_mul] at ih ⊢
        rw [pow_succ']
        simp only [adj] at ih
        simp [Matrix.mul_apply,Fin.sum_univ_two,adj,evT_zero,evX_self,ih.1,ih.2,pow_succ']
    | succ a ih =>
      rw [show basis T (X : Enumerator) (a+1) b =
        transfer false T X * basis T X a b by rw [basis,basis,pow_succ',mul_assoc]]
      simp [Matrix.mul_apply,Fin.sum_univ_two,transfer,evT_zero,evX_self,ih.1,ih.2,pow_succ']
  rw [diff,map_sub,e.1,e.2]

def window (p : Enumerator) := (1-X)^2 * p

def oriented (h g : ℕ) : Enumerator :=
  X^h * (1+X)^2 * ((1-X)*((g:Enumerator)*X-(h:Enumerator))-4*X)

def basisTerm (a b c d : ℕ) :=
  Matrix.trace (marked X * basis T X a b * marked X * basis T X c d)

theorem cleared_value (a b c d n : ℕ) :
    box 2 n (window (basisTerm a b c d)) =
      box 0 n (term (b+d) + term (a+c) + oriented (a+d) (b+c) + oriented (b+c) (a+d)) := by
  obtain ⟨e,he⟩ := trace_basis T (X : Enumerator) (b+c) (a+d)
  let B : Enumerator := (1+X)^2 * (1-X)^2 * (X^(a+d)+X^(b+c))
  let J : Enumerator := (1+X)^2 * ((1-X)*diagTerm X (b+c) (a+d) +
    (1+X)^2 * diff (basis T X a b) * diff (basis T X c d))
  have id : window (basisTerm a b c d) =
      B + T^2*J + T^4*((1+X)^2 * (1-X) * e) := by
    unfold window basisTerm
    rw [swaps_basis,pow_two (1-(X:Enumerator)),mul_assoc (1-X) (1-X),he]
    unfold B J
    ring
  have plain : box 2 n B = box 0 n B := by
    have he' : B = (X^(a+d) - (2:ℕ) • X^(a+d+2) + X^(a+d+4)) +
        (X^(b+c) - (2:ℕ) • X^(b+c+2) + X^(b+c+4)) := by
      unfold B
      simp only [pow_add,nsmul_eq_mul]
      push_cast
      ring
    have hx (k r : ℕ) : box k n (X^r) = if r ≤ n then 1 else 0 := by
      simpa using box_term k n 0 r
    rw [he']
    simp only [map_add,map_sub,map_nsmul,hx]
  rw [id,map_add,map_add,box_high 2 n 4 (by decide),add_zero,plain,
    box_shift 2 n 2 (by decide),show 2-2 = (0:ℕ) by rfl,← map_add]
  apply box_zero_congr
  unfold B J oriented term diagTerm
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_natCast,map_ofNat,diff_eval,evX_self,
    pow_add]
  ring

end

noncomputable section

theorem recover (k d : ℕ) (P : Enumerator) :
    (∑ j ∈ range (d+1), box k j ((1-X)*P)) = box k d P := by
  have base : box k 0 (X*P) = 0 := by
    simpa using box_X_pow_mul_zero k 0 1 (by decide) P
  have succ (i : ℕ) : box k (i+1) (X*P) = box k i P := by
    rw [box_apply,box_apply,sum_range_succ']
    simp [coeff_X_mul]
  induction d with
  | zero => simp [sub_mul,base]
  | succ n ih =>
    rw [sum_range_succ,ih,sub_mul,one_mul,map_sub,succ]
    ring

theorem recover_two (k d : ℕ) (P : Enumerator) :
    box k d P = ∑ i ∈ range (d+1), ∑ j ∈ range (i+1), box k j (window P) := by
  simp only [window,pow_two,mul_assoc,recover]

def U (x : ℤ) := if x < 0 then 0 else 2*x^2+2*x+1
def Ustep (x : ℤ) := if x < 0 then 0 else if x=0 then 1 else 4*x
def term2 (a : ℕ) : Enumerator := X^a * (1+X)^2
def fixed (d a : ℕ) : ℤ := ∑ i ∈ range (d+1), ∑ j ∈ range (i+1),
  WangSorting.PairChord.bin4 ((j:ℤ)-a)

theorem term2_step (j a : ℕ) :
    box 0 j (term2 a) = Ustep ((j:ℤ)-a) - Ustep ((j:ℤ)-a-1) := by
  have hx (r : ℕ) : box 0 j (X^r) = if r ≤ j then 1 else 0 := by
    simpa using box_term 0 j 0 r
  have e : term2 a = X^a + (2:ℕ) • X^(a+1) + X^(a+2) := by
    simp [term2,pow_add]
    ring
  rw [e]
  simp only [map_add,map_nsmul,hx]
  simp only [nsmul_eq_mul,Ustep]
  norm_num
  split_ifs <;> omega

theorem Udiff (x : ℤ) : U x - U (x-1) = Ustep x := by
  by_cases h : x = 0
  · subst x; decide
  by_cases h' : x < 0
  · simp [U,Ustep,h',show x-1 < 0 by omega]
  simp only [U,Ustep,if_neg h',if_neg h,if_neg (by omega : ¬x-1 < 0)]
  ring

theorem term2_sum (d a : ℕ) :
    (∑ i ∈ range (d+1), ∑ j ∈ range (i+1), box 0 j (term2 a)) = U ((d:ℤ)-a) := by
  have telescope (f : ℤ → ℤ) (hf : ∀ x, x < 0 → f x = 0) (n : ℕ) :
      (∑ i ∈ range (n+1), (f ((i:ℤ)-a) - f ((i:ℤ)-a-1))) = f ((n:ℤ)-a) := by
    induction n with
    | zero =>
      rw [sum_range_one,hf _ (by omega : (0:ℕ) - (a:ℤ) - 1 < 0),sub_zero]
    | succ n ih =>
      rw [sum_range_succ,ih,Nat.cast_succ,show (n:ℤ)+1-a-1 = n-a by omega]
      ring
  simp only [term2_step,telescope Ustep (by intro x hx; exact if_pos hx)]
  simp only [← Udiff]
  exact telescope U (by intro x hx; exact if_pos hx) d

def directed (d h g : ℕ) :=
  (-(h:ℤ)) * U ((d:ℤ)-h) + ((h:ℤ)+g-4)*U ((d:ℤ)-h-1) - (g:ℤ)*U ((d:ℤ)-h-2)

theorem oriented_sum (d h g : ℕ) :
    (∑ i ∈ range (d+1), ∑ j ∈ range (i+1), box 0 j (oriented h g)) = directed d h g := by
  have e : oriented h g = (h+g) • term2 (h+1) - h • term2 h -
      (4:ℕ) • term2 (h+1) - g • term2 (h+2) := by
    simp only [oriented,term2,nsmul_eq_mul,pow_add]
    push_cast
    ring
  rw [e]
  simp only [map_sub,map_nsmul]
  simp only [nsmul_eq_mul,sum_sub_distrib,← mul_sum,term2_sum,
    directed,Nat.cast_add,Nat.cast_one,sub_add_eq_sub_sub]
  push_cast
  ring

theorem basis_value (a b c d n : ℕ) :
    box 2 n (basisTerm a b c d) =
      fixed n (b+d) + fixed n (a+c) +
      directed n (a+d) (b+c) + directed n (b+c) (a+d) := by
  rw [recover_two]
  simp only [cleared_value,map_add,sum_add_distrib,oriented_sum,term_value,fixed]

end

noncomputable section

/-- An exact expression for every two-site mask at the actual change cutoff.
The common term depends only on the radius and the counts of the two bits. -/
theorem mask_value (cs : Mask) (hc : cs.count none = 2) (n : ℕ) :
    box 2 n (Matrix.trace (mass T X cs)) =
      fixed n ((erase cs).count true - 2) + fixed n ((erase cs).count false) +
      directed n (cost false cs) (cost true cs) +
      directed n (cost true cs) (cost false cs) := by
  obtain ⟨x,y,z,rfl⟩ := split_two cs hc
  have tail (s : Bool) : cost s (z.map some) = z.count (!s) := by
    simpa [cost] using cost_split z [] s
  rw [trace_split T (X : Enumerator)]
  rw [show Matrix.trace (marked X * basis T X (y.count false) (y.count true) * marked X *
      basis T X (z.count false+x.count false) (z.count true+x.count true)) =
      basisTerm (y.count false) (y.count true)
        (z.count false+x.count false) (z.count true+x.count true) by rfl,basis_value]
  simp [cost_split,cost,tail,TraceFour.erase,Function.comp_def]
  congr 2
  · congr 2 <;> omega
  · congr 1 <;> omega
  · omega
  · omega

private theorem sum_masks (cs : List Mask) (d : ℕ) :
    box 2 d (Matrix.trace ((cs.map (mass T X)).sum)) =
    (cs.map (fun c => box 2 d (Matrix.trace (mass T X c)))).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp only [List.map_cons,List.sum_cons,Matrix.trace_add,map_add,ih]

theorem part_two (xs : List Bool) (d : ℕ) :
    part 4 d xs 2 = ((masks xs 2).map (fun cs =>
      fixed d (xs.count true - 2) + fixed d (xs.count false) +
      directed d (cost false cs) (cost true cs) +
      directed d (cost true cs) (cost false cs))).sum := by
  unfold part
  rw [grade_masks,show 4 - 2 = (2 : ℕ) by rfl,sum_masks]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cs hcs
  obtain ⟨hc,he⟩ := mask_spec xs 2 cs hcs
  rw [mask_value cs hc,he]

end
end WangSorting.TraceTwo
