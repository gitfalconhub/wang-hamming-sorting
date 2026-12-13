import MatrixStep
import WordEncoding

/-! Universal trace factoring for permuted words.
The four coordinates are the traces of Y, AY, BY, ABY. Evaluating at
two commuting pairs proves divisibility before any specialization. -/
namespace Wang.WordTrace
open Wang.TraceSpecialization Wang.WordEncoding Polynomial
variable {S T : Type*} [CommRing S] [CommRing T]
set_option maxHeartbeats 1500000

structure Quad (S : Type*) where
  y : S
  a : S
  b : S
  ab : S

def step (r p w : S) : Bool → Quad S → Quad S
  | false, f => ⟨f.a, r*f.a - p*f.y, (w - r^2)*f.y + r*(f.a+f.b) - f.ab,
                 w*f.a + p*f.b - p*r*f.y⟩
  | true, f => ⟨f.b, f.ab, r*f.b - p*f.y, r*f.ab - p*f.a⟩

def states (r p w : S) : List Bool → Quad S
  | [] => ⟨2,r,r,w⟩
  | b :: xs => step r p w b (states r p w xs)

def traces (A B Y : Mat₂ S) : Quad S :=
  ⟨Matrix.trace Y, Matrix.trace (A*Y), Matrix.trace (B*Y), Matrix.trace (A*B*Y)⟩

theorem states_eq (A B : Mat₂ S) {r p w : S}
    (ha : A.trace = r) (hb : B.trace = r)
    (hpa : A.det = p) (hpb : B.det = p) (hw : (A*B).trace = w)
    (xs : List Bool) :
    states r p w xs = traces A B (word A B xs) := by
  induction xs with
  | nil =>
    simp [states, traces, word, ha, hb, hw, Matrix.trace_one]
  | cons b xs ih =>
    rw [states, ih, word]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, step, traces]
      rw [← mul_assoc A A, ← mul_assoc B A, ← mul_assoc (A*B) A,
        MatrixStep.square A ha hpa, MatrixStep.swap A B ha hb hw,
        MatrixStep.sandwich A B hb hpa hw]
      simp only [sub_mul, add_mul, smul_mul_assoc, one_mul, Matrix.trace_sub,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    · simp only [↓reduceIte, step, traces]
      rw [← mul_assoc A B, ← mul_assoc B B, ← mul_assoc (A*B) B, mul_assoc A B B,
        MatrixStep.square B hb hpb]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

def mapped (g : S →+* T) (f : Quad S) : Quad T :=
  ⟨g f.y, g f.a, g f.b, g f.ab⟩

theorem states_map (g : S →+* T) (r p w : S) (xs : List Bool) :
    mapped g (states r p w xs) = states (g r) (g p) (g w) xs := by
  induction xs with
  | nil =>
    simp [mapped, states]
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  | cons b xs ih =>
    rw [states, states, ← ih]
    cases b <;> simp [mapped, step]

noncomputable def poly (r p : S) (xs : List Bool) : Polynomial S :=
  (states (C r) (C p) X xs).y

theorem eval_poly (r p w : S) (xs : List Bool) :
    (poly r p xs).eval w = (states r p w xs).y := by
  have h := congrArg Quad.y (states_map (evalRingHom w) (C r) (C p) X xs)
  simpa [poly, mapped] using h

theorem trace_poly (A B : Mat₂ S) {r p w : S}
    (ha : A.trace = r) (hb : B.trace = r)
    (hpa : A.det = p) (hpb : B.det = p) (hw : (A*B).trace = w)
    (xs : List Bool) :
    (poly r p xs).eval w = (word A B xs).trace := by
  rw [eval_poly, states_eq A B ha hb hpa hpb hw]
  rfl

theorem perm_roots (r p : S) {xs ys : List Bool} (h : xs.Perm ys) :
    (poly r p xs - poly r p ys).eval (2*p) = 0 ∧
    (poly r p xs - poly r p ys).eval (r^2-2*p) = 0 := by
  have e := trace_poly (altA r p) (altB r p) (altA_trace r p) (altB_trace r p)
    (altA_det r p) (altB_det r p) (alt_trace r p)
  have f := trace_poly (altA r p) (altA r p) (altA_trace r p) (altA_trace r p)
    (altA_det r p) (altA_det r p) (same_trace r p)
  constructor
  · rw [eval_sub, e, e, word_perm _ _ (alt_comm r p) h, sub_self]
  · rw [eval_sub, f, f, word_perm _ _ rfl h, sub_self]

theorem perm_factor [IsDomain S] (r p : S) (hn : r^2-2*p ≠ 2*p)
    {xs ys : List Bool} (h : xs.Perm ys) :
    ∃ Q : Polynomial S, poly r p xs - poly r p ys =
      (X-C (2*p)) * (C (r^2-2*p)-X) * Q := by
  have roots := perm_roots r p h
  exact trace_gap_division _ _ _ hn roots.1 roots.2

#print axioms states_eq
#print axioms states_map
#print axioms trace_poly
#print axioms perm_roots
#print axioms perm_factor
end Wang.WordTrace
