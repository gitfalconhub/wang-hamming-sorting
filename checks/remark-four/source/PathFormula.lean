import JointTrace

/-! A polynomial identity on the two actual change-counting path matrices
for every binary word. Only formal polynomials and finite sums occur. -/
noncomputable section
namespace Wang.PathFormula
open Polynomial Wang.TraceTail Wang.UniversalGap Wang.TraceSpecialization
  Wang.WordEncoding Wang.WordTrace Wang.QuotientMirror Wang.JointTrace
  Wang.TraceRebuild
variable {S R : Type*} [CommRing S] [CommRing R]
set_option maxHeartbeats 1700000

theorem natural_value (g : R →+* S) (r p w : R) (Q : Triple) :
    g (value r p w Q) = value (g r) (g p) (g w) Q := by
  have he : g.comp (value r p w) = value (g r) (g p) (g w) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · exact Subsingleton.elim _ _
        · change g (value r p w (C p₀)) = value (g r) (g p) (g w) (C p₀)
          simp
      · change g (value r p w (C r₀)) = value (g r) (g p) (g w) (C r₀)
        simp
    · simp
  exact DFunLike.congr_fun he Q

theorem specialize_quotient (Q : Triple) (z : S) :
    (vmap z Q).map (evalRingHom z) = quotient z z Q := by
  change mapRingHom (evalRingHom z) (vmap z Q) = quotient z z Q
  rw [vmap, natural_value]
  have two : mapRingHom (evalRingHom z) (2 : TV S) = 2 := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  unfold quotient mixedTrace commonTrace commonDet
  simp only [map_mul, map_add, map_pow, map_sub, map_one, two]
  simp

def normalized (z : S) (Q : Triple) := C ((1+z)^2) * quotient z z Q

theorem normal_coeff (ys : List Bool) {Q : Triple} (h : Represents (sorted ys) ys Q)
    (z : S) (b : ℕ) :
    (normalized z Q).coeff b = weighted (extracted ys z b).coeff z b := by
  rw [normalized, coeff_C_mul, ← specialize_quotient, coeff_map, ← evaluated ys h]
  rfl

theorem primed_factor (ys : List Bool) {Q : Triple} (h : Represents (sorted ys) ys Q)
    (z : S) :
    primed z z (sorted ys) - primed z z ys =
      (1-X)*C (1-z)^2*X*normalized z Q := by
  have he : primed z z (sorted ys) - primed z z ys =
      (1-X)*(1-C z)*(X*(1-C z)*(1+C z)^2*quotient z z Q) :=
    gap_at_zero (encoded_gap h (C z) (C z) X)
  rw [he, normalized, map_sub, map_pow, map_add, map_one]
  ring

def paths (z : S) (ys : List Bool) : Polynomial S :=
  (word (pathA (C z) X).transpose (pathB (C z) X).transpose ys).trace

def change (S : Type*) [CommRing S] : Polynomial S →+* Polynomial S :=
  compRingHom (X^2)

theorem same_trace {x : Polynomial S} (hx : x = X) (A B : Mat₂ (Polynomial S))
    (h : changeBasis x * A = B * changeBasis x) : A.trace = B.trace := by
  subst x
  have h0 := congrArg (fun M : Mat₂ (Polynomial S) => M 0 0) h
  have h1 := congrArg (fun M : Mat₂ (Polynomial S) => M 1 1) h
  simp [changeBasis, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
  have eq : A 0 0 = B 0 0 := by
    rw [mul_comm (B 0 0)] at h0
    ext i
    have hi := congrArg (fun p : Polynomial S => p.coeff (i+1)) h0
    simpa using hi
  simp [Matrix.trace, Fin.sum_univ_two, h1, eq]

theorem primed_states (z t v : S) (ys : List Bool) :
    (word (primedA z t v) (primedB z t v) ys).trace =
      (states (commonTrace z) (commonDet z t v) (mixedTrace z t v) ys).y := by
  obtain ⟨ha,hb,hpa,hpb,hw⟩ := primed_invariants z t v
  rw [states_eq _ _ ha hb hpa hpb hw]
  rfl

theorem paths_eq (z : S) (ys : List Bool) :
    paths z ys = change S (primed z z ys) := by
  rw [paths, ← same_trace rfl _ _ (path_word (C z) X ys), primed, primed_states, primed_states]
  have h := congrArg Quad.y (states_map (change S) (commonTrace (C z))
    (commonDet (C z) (C z) X) (mixedTrace (C z) (C z) X) ys)
  have two : change S 2 = 2 := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  have chX : change S X = X^2 := by simp [change]
  have chC : change S (C z) = C z := by simp [change]
  simpa only [mapped, commonTrace, commonDet, mixedTrace, map_add, map_one, map_sub,
    map_mul, map_pow, two, chX, chC] using h.symm

/-- The grouped-minus-original path trace equals (1−X²)(1−z)²X² F(X²).
The b-th coefficient of F is the joint weighted extraction for cutoff 2b+2. -/
theorem path_formula (ys : List Bool) (z : S) :
    ∃ F : Polynomial S,
      paths z (sorted ys) - paths z ys = (1-X^2)*C (1-z)^2*X^2*change S F ∧
      ∀ b : ℕ, F.coeff b = weighted (extracted ys z b).coeff z b := by
  obtain ⟨Q,h⟩ := exists_quotient (sorted_perm ys)
  refine ⟨normalized z Q, ?_, normal_coeff ys h z⟩
  rw [paths_eq, paths_eq, ← map_sub, primed_factor ys h]
  have chX : change S X = X^2 := by simp [change]
  have chC : change S (C (1-z)) = C (1-z) := by simp [change]
  rw [map_mul, map_mul, map_mul, map_sub, map_one, chX, map_pow, chC]

#print axioms natural_value
#print axioms specialize_quotient
#print axioms normal_coeff
#print axioms primed_factor
#print axioms paths_eq
#print axioms path_formula
end Wang.PathFormula
