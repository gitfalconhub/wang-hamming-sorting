import WordTrace
import GroupedTrace

/-! A universal integral trace-gap polynomial valid even where the two roots
coincide. Its coefficients are formed before the choice of any target ring. -/
namespace Wang.UniversalGap
open Wang.TraceSpecialization Wang.WordEncoding Wang.WordTrace Polynomial
variable {S : Type*} [CommRing S]
set_option maxHeartbeats 1300000

abbrev Params := Polynomial (Polynomial ℤ)
abbrev Triple := Polynomial Params

noncomputable def r₀ : Params := X
noncomputable def p₀ : Params := C X
noncomputable def substitute (r p : S) : Params →+* S :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom S) p) r

noncomputable def value (r p w : S) : Triple →+* S :=
  eval₂RingHom (substitute r p) w

@[simp] theorem sub_r (r p : S) : substitute r p r₀ = r := by simp [substitute, r₀]
@[simp] theorem sub_p (r p : S) : substitute r p p₀ = p := by simp [substitute, p₀]
@[simp] theorem val_r (r p w : S) : value r p w (C r₀) = r := by simp [value]
@[simp] theorem val_p (r p w : S) : value r p w (C p₀) = p := by simp [value]
@[simp] theorem val_w (r p w : S) : value r p w X = w := by simp [value]

theorem distinct : r₀^2 - 2*p₀ ≠ 2*p₀ := by
  intro h
  have he := congrArg (substitute (1 : ℤ) 0) h
  simp at he

theorem value_poly (r p w : S) (xs : List Bool) :
    value r p w (poly r₀ p₀ xs) = (states r p w xs).y := by
  have h := congrArg Quad.y (states_map (value r p w) (C r₀) (C p₀) X xs)
  simpa [poly, mapped] using h

def Represents (xs ys : List Bool) (Q : Triple) : Prop :=
  poly r₀ p₀ xs - poly r₀ p₀ ys =
    (X-C (2*p₀)) * (C (r₀^2-2*p₀)-X) * Q

theorem exists_quotient {xs ys : List Bool} (h : xs.Perm ys) :
    ∃ Q, Represents xs ys Q := perm_factor r₀ p₀ distinct h

theorem evaluate_gap {xs ys : List Bool} {Q : Triple} (h : Represents xs ys Q)
    (A B : Mat₂ S) {r p w : S} (ha : A.trace = r) (hb : B.trace = r)
    (hpa : A.det = p) (hpb : B.det = p) (hw : (A*B).trace = w) :
    (word A B xs).trace - (word A B ys).trace =
      (w - 2*p) * (r^2 - 2*p - w) * value r p w Q := by
  have he := congrArg (value r p w) h
  have h2 : value r p w (C (2:Params)) = 2 := by
    rw [← one_add_one_eq_two, map_add, map_one, map_add, map_one, one_add_one_eq_two]
  rw [map_sub (value r p w), value_poly, value_poly, states_eq A B ha hb hpa hpb hw,
    states_eq A B ha hb hpa hpb hw] at he
  have htwo : value r p w (C (2*p₀)) = 2*p := by
    rw [map_mul C, map_mul (value r p w), h2, val_p]
  have hsub : value r p w (C (r₀^2 - 2*p₀)) = r^2 - 2*p := by
    rw [map_sub C, map_sub (value r p w), htwo, map_pow C, map_pow (value r p w), val_r]
  rw [map_mul (value r p w), map_mul (value r p w), map_sub (value r p w),
    map_sub (value r p w), val_w, htwo, hsub] at he
  exact he

theorem encoded_gap {xs ys : List Bool} {Q : Triple} (h : Represents xs ys Q)
    (z t v : S) :
    FactoredGap z t v (word (primedA z t v) (primedB z t v) xs).trace
      (word (primedA z t v) (primedB z t v) ys).trace
      (value (commonTrace z) (commonDet z t v) (mixedTrace z t v) Q) := by
  obtain ⟨ha,hb,hpa,hpb,hw⟩ := primed_invariants z t v
  exact evaluate_gap h _ _ ha hb hpa hpb hw

def sorted (ys : List Bool) :=
  List.replicate (ys.count true) true ++ List.replicate (ys.count false) false

theorem sorted_perm (ys : List Bool) : (sorted ys).Perm ys := by
  rw [List.perm_iff_count]
  intro b
  cases b <;> simp [sorted, List.count_replicate]

theorem sorted_gap (ys : List Bool) :
    ∃ Q : Triple, Represents (sorted ys) ys Q ∧ ∀ z t v : S,
    (word (primedA z t v) (primedB z t v) (sorted ys)).trace -
      (word (primedA z t v) (primedB z t v) ys).trace =
      v * (1+t)^2 * ((z-1)^2 - v*(1-t)^2) *
        value (commonTrace z) (commonDet z t v) (mixedTrace z t v) Q := by
  obtain ⟨Q,h⟩ := exists_quotient (sorted_perm ys)
  exact ⟨Q, h, fun z t v => primed_gap (encoded_gap h z t v)⟩

#print axioms exists_quotient
#print axioms evaluate_gap
#print axioms encoded_gap
#print axioms sorted_perm
#print axioms sorted_gap
end Wang.UniversalGap
