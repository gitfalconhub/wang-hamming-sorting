import LaurentSign

/-! The two-slot encoding in the variable marking the retained length.
The unnormalised slots have diagonal variable x and no inverse powers.
Pairing them replaces the v variable of the primed trace by x². -/

noncomputable section
namespace Wang.EncodeTail
open Polynomial Wang.TraceTail Wang.TraceSpecialization Wang.WordEncoding
  WangSorting.IntervalCone Wang.PathFormula Wang.WordTrace
variable {S : Type*} [CommRing S]
set_option maxHeartbeats 1400000

def slot (z t x : S) (a : ℕ) : Mat₂ S := !![x * geom z a, 1; z^a, x*t*geom z a]

def encode : List Bool → List ℕ
  | [] => []
  | b :: l => (if b then [0,1] else [1,0]) ++ encode l

theorem encode_length (ys : List Bool) : (encode ys).length = 2*ys.length := by
  induction ys with
  | nil => simp [encode]
  | cons b l ih =>
    cases b <;> simp [encode, ih] <;> omega

theorem encode_sum (ys : List Bool) : (encode ys).sum = ys.length := by
  induction ys with
  | nil => simp [encode]
  | cons b l ih =>
    cases b <;> simp [encode, ih, Nat.add_comm]

theorem encode_product (z t x : S) (ys : List Bool) :
    ((encode ys).map (slot z t x)).prod =
      word (slot z t x 1 * slot z t x 0) (slot z t x 0 * slot z t x 1) ys := by
  induction ys with
  | nil => simp [encode, word]
  | cons b l ih =>
    cases b <;> simp [encode, word, ih, mul_assoc]

theorem pair_intertwining (z t x : S) :
    changeBasis x * primedA z t (x^2) =
        (slot z t x 1 * slot z t x 0) * changeBasis x ∧
    changeBasis x * primedB z t (x^2) =
        (slot z t x 0 * slot z t x 1) * changeBasis x := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [changeBasis, primedA, primedB, slot, Matrix.mul_apply, Fin.sum_univ_two,
      geom]
  all_goals ring

theorem encoded_intertwining (z t x : S) (ys : List Bool) :
    changeBasis x * word (primedA z t (x^2)) (primedB z t (x^2)) ys =
      ((encode ys).map (slot z t x)).prod * changeBasis x := by
  rw [encode_product]
  obtain ⟨ha,hb⟩ := pair_intertwining z t x
  exact word_intertwining _ _ _ _ _ ha hb ys

theorem encode_trace (z t : S) (ys : List Bool) :
    Matrix.trace (((encode ys).map (slot (C z) (C t) X)).prod) =
      change S (primed z t ys) := by
  rw [← Wang.PathFormula.same_trace rfl _ _ (encoded_intertwining (C z) (C t) X ys),
    primed, primed_states, primed_states]
  have h := congrArg Quad.y (states_map (change S) (commonTrace (C z))
    (commonDet (C z) (C t) X) (mixedTrace (C z) (C t) X) ys)
  have two : change S 2 = 2 := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  have chX : change S X = X^2 := by simp [change]
  have chC (c : S) : change S (C c) = C c := by simp [change]
  simpa only [mapped, commonTrace, commonDet, mixedTrace, map_add, map_one, map_sub,
    map_mul, map_pow, two, chX, chC] using h.symm

theorem strip_even (k : ℕ) (P : Polynomial S) :
    strip (2*k) (change S P) = change S (strip k P) := by
  ext i
  rw [strip_coeff]
  change (expand S 2 P).coeff (i+2*k) = (expand S 2 (strip k P)).coeff i
  rw [coeff_expand (by decide : 0 < 2), coeff_expand (by decide : 0 < 2), strip_coeff]
  simp only [show 2 ∣ i+2*k ↔ 2 ∣ i by omega,
    show (i+2*k)/2 = i/2+k by omega]

theorem tail_even (a : S) (k : ℕ) (P : Polynomial S) :
    tail a (2*k) (change S P) = tail (a^2) k P := by
  rw [tail, tail, strip_even]
  exact expand_eval 2 (strip k P) a

theorem encode_tail (ys : List Bool) (z t a : S) (b : ℕ) :
    tail a (2*b+4) (Matrix.trace (((encode ys).map (slot (C z) (C t) X)).prod)) =
      tail (a^2) (b+2) (primed z t ys) := by
  rw [encode_trace, show 2*b+4=2*(b+2) by omega, tail_even]

#print axioms encode_length
#print axioms encode_sum
#print axioms encode_product
#print axioms pair_intertwining
#print axioms encoded_intertwining
#print axioms encode_trace
#print axioms strip_even
#print axioms tail_even
#print axioms encode_tail
end Wang.EncodeTail
