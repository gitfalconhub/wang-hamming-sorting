import ShiftBasis

/-! The reciprocal polynomial in Part II, including the extraction of an
arbitrary v coefficient of the integral quotient for the actual word. -/
noncomputable section
namespace Wang.QuotientMirror
open Polynomial Wang.TraceSpecialization Wang.UniversalGap Wang.ShiftBasis
  Wang.ReciprocalRebuild
variable {S R : Type*} [CommRing S] [CommRing R]
set_option maxHeartbeats 1400000

abbrev TV (S : Type*) [CommRing S] := Polynomial (Polynomial S)

def Supported (F : TV S) := ∀ n, Piece n (F.coeff n)

theorem constant (c : S) : Supported (C (C c)) := by
  intro n
  cases n with
  | zero => simpa using Piece.atom 0 0 c
  | succ i => simpa using (Piece.zero (S:=S) (i+1))

theorem linear (f : Polynomial S) (h : Piece 1 f) : Supported (C f * X) := by
  intro n
  by_cases hn : n = 1
  · subst n
    simpa using h
  · rw [coeff_C_mul, coeff_X, if_neg (by omega), mul_zero]
    exact Piece.zero n

theorem plus {F G : TV S} (hf : Supported F) (hg : Supported G) :
    Supported (F+G) := by
  intro n
  rw [coeff_add]
  exact Piece.add (hf n) (hg n)

theorem times {F G : TV S} (hf : Supported F) (hg : Supported G) :
    Supported (F*G) := by
  intro n
  rw [coeff_mul]
  have aux : ∀ (s : Finset (ℕ × ℕ)), (∀ i ∈ s, i.1+i.2 = n) →
      Piece n (∑ i ∈ s, F.coeff i.1 * G.coeff i.2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Piece.zero]
    | @insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      apply Piece.add
      · have hx := piece_mul (hf a.1) (hg a.2)
        rwa [hs a (Finset.mem_insert_self a s)] at hx
      · exact ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
  exact aux _ (fun i hi => Finset.mem_antidiagonal.mp hi)

theorem diff {F G : TV S} (hf : Supported F) (hg : Supported G) :
    Supported (F-G) := by
  have h := plus hf (times (constant (-1 : S)) hg)
  convert h using 1
  simp only [map_neg, map_one]
  ring

theorem power {F : TV S} (hf : Supported F) (n : ℕ) : Supported (F^n) := by
  induction n with
  | zero => simpa using constant (1 : S)
  | succ n ih => rw [pow_succ]; exact times ih hf

theorem all_values (g : Polynomial R →+* TV S) (hx : Supported (g X))
    (hc : ∀ a, Supported (g (C a))) (f : Polynomial R) : Supported (g f) := by
  induction f using Polynomial.induction_on' with
  | add f g' hf hg =>
    rw [map_add]
    exact plus hf hg
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact times (hc a) (power hx n)

def vmap (z : S) : Triple →+* TV S :=
  value (commonTrace (C (C z))) (commonDet (C (C z)) (C X) X)
    (mixedTrace (C (C z)) (C X) X)

theorem supported (z : S) (Q : Triple) : Supported (vmap z Q) := by
  have hr : Supported (commonTrace (C (C z))) := by
    simpa [commonTrace] using constant (1+z)
  have hp : Supported (commonDet (C (C z)) (C X) X) := by
    apply diff (constant z)
    apply linear
    simpa using (Piece.atom 1 0 (1:S))
  have hw : Supported (mixedTrace (C (C z)) (C X) X) := by
    unfold mixedTrace
    apply plus
    · simpa [two_mul] using plus hp hp
    · rw [mul_comm, ← map_one (C : Polynomial S →+* TV S), ← map_add, ← map_pow]
      apply linear
      simpa using (Piece.atom 0 1 (1:S))
  apply all_values (vmap z) _ _ Q
  · simpa [vmap] using hw
  intro a
  simp only [vmap, value, coe_eval₂RingHom, eval₂_C]
  apply all_values (substitute _ _) _ _ a
  · simpa [substitute] using hr
  intro b
  simp only [substitute, coe_eval₂RingHom, eval₂_C]
  apply all_values (eval₂RingHom (Int.castRingHom _) _) _ _ b
  · simpa using hp
  intro c
  simpa using constant (c : S)

def L (z : S) (Q : Triple) (b : ℕ) := (vmap z Q).coeff b

theorem mirror (z : S) (Q : Triple) (b : ℕ) :
    Mirror (2*(b:ℤ)) (extended (L z Q b)) :=
  piece_mirror (supported z Q b)

theorem reconstruct_L (z : S) (Q : Triple) (b : ℕ) (P : ℕ → S)
    (hP : ∀ i : ℕ, i ≤ b →
      stepSub (stepSub (extended (L z Q b))) i = P i) :
    extended (L z Q b) = rebuild b P := by
  apply reconstruct b P _ _ (mirror z Q b) hP
  intro i hi
  simp [extended,hi]

#print axioms times
#print axioms all_values
#print axioms supported
#print axioms mirror
#print axioms reconstruct_L

end Wang.QuotientMirror
