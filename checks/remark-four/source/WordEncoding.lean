import TraceSpecialization

/-! Word products and two commuting evaluations for the trace polynomial.
The encoding statements here are identities of matrices over a commutative
ring. They require neither an inverse for the change of basis nor a field. -/
namespace Wang.WordEncoding

open Wang.TraceSpecialization
open scoped Matrix

variable {S : Type*} [CommRing S]

def word (A B : Mat₂ S) : List Bool → Mat₂ S
  | [] => 1
  | b :: xs => (if b then B else A) * word A B xs

theorem word_append (A B : Mat₂ S) (xs ys : List Bool) :
    word A B (xs ++ ys) = word A B xs * word A B ys := by
  induction xs with
  | nil => simp [word]
  | cons b xs ih => simp only [List.cons_append, word, ih, mul_assoc]

theorem word_replicate (A B : Mat₂ S) (n : ℕ) (b : Bool) :
    word A B (List.replicate n b) = (if b then B else A) ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih => rw [List.replicate_succ, word, ih, pow_succ']

theorem word_perm (A B : Mat₂ S) (hc : A * B = B * A)
    {xs ys : List Bool} (h : xs.Perm ys) : word A B xs = word A B ys := by
  induction h with
  | nil => rfl
  | cons b _ ih => simp only [word, ih]
  | swap b c xs =>
    cases b <;> cases c <;> simp [word, ← mul_assoc, hc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def altA (r p : S) : Mat₂ S := !![r, -p; 1, 0]
def altB (r p : S) : Mat₂ S := !![0, p; -1, r]

theorem altA_det (r p : S) : (altA r p).det = p := by
  simp [altA, Matrix.det_fin_two]

theorem altB_det (r p : S) : (altB r p).det = p := by
  simp [altB, Matrix.det_fin_two]

theorem altA_trace (r p : S) : (altA r p).trace = r := by
  simp [altA, Matrix.trace, Fin.sum_univ_two]

theorem altB_trace (r p : S) : (altB r p).trace = r := by
  simp [altB, Matrix.trace, Fin.sum_univ_two]

theorem alt_comm (r p : S) : altA r p * altB r p = altB r p * altA r p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [altA, altB, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

theorem alt_trace (r p : S) : (altA r p * altB r p).trace = 2 * p := by
  simp [altA, altB, Matrix.trace, Fin.sum_univ_two, two_mul]

theorem same_trace (r p : S) : (altA r p * altA r p).trace = r ^ 2 - 2 * p := by
  simp [altA, Matrix.trace, Fin.sum_univ_two]
  ring

theorem word_smul (u : S) (A B : Mat₂ S) (xs : List Bool) :
    word (u • A) (u • B) xs = u ^ xs.length • word A B xs := by
  induction xs with
  | nil => simp [word]
  | cons b xs ih =>
    cases b <;> simp only [word, Bool.false_eq_true, ↓reduceIte, ih,
      List.length_cons, pow_succ, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem encode_word (z t u v : S) (huv : u * v = 1) (xs : List Bool) :
    word (slotOne z t u * slotZero u) (slotZero u * slotOne z t u) xs =
      u ^ xs.length • word (primedA z t v) (primedB z t v) xs := by
  obtain ⟨ha, hb⟩ := encode_letters z t u v huv
  rw [ha, hb, word_smul]

theorem word_intertwining (A B C D T : Mat₂ S)
    (ha : T * A = C * T) (hb : T * B = D * T) (xs : List Bool) :
    T * word A B xs = word C D xs * T := by
  induction xs with
  | nil => simp [word]
  | cons b xs ih =>
    cases b
    · simp only [word, Bool.false_eq_true, ↓reduceIte]
      rw [← mul_assoc, ha, mul_assoc, ih, ← mul_assoc]
    · simp only [word, ↓reduceIte]
      rw [← mul_assoc, hb, mul_assoc, ih, ← mul_assoc]

theorem path_word (z x : S) (xs : List Bool) :
    changeBasis x * word (primedA z z (x ^ 2)) (primedB z z (x ^ 2)) xs =
      word (pathA z x).transpose (pathB z x).transpose xs * changeBasis x := by
  obtain ⟨ha, hb⟩ := path_intertwining z x
  exact word_intertwining _ _ _ _ _ ha hb xs

#print axioms word_append
#print axioms word_replicate
#print axioms word_perm
#print axioms altA_det
#print axioms altB_det
#print axioms altA_trace
#print axioms altB_trace
#print axioms alt_comm
#print axioms alt_trace
#print axioms same_trace
#print axioms encode_word
#print axioms path_word

end Wang.WordEncoding
