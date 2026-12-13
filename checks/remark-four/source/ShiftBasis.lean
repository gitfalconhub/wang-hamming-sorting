import UniversalGap
import ReciprocalRebuild

/-! Shifted powers of 1 + X. The index of a piece records its symmetry
center, including a possible initial string of zero coefficients. -/

namespace Wang.ShiftBasis

open Polynomial Wang.ReciprocalRebuild

variable {S : Type*} [CommRing S]

inductive Piece : ℕ → Polynomial S → Prop
  | atom (a b : ℕ) (c : S) :
      Piece (a + b) (C c * (X ^ a * (1 + X) ^ (2 * b)))
  | zero (n : ℕ) : Piece n 0
  | add {n : ℕ} {f g : Polynomial S} : Piece n f → Piece n g → Piece n (f + g)

def extended (f : Polynomial S) (i : ℤ) : S :=
  if i < 0 then 0 else f.coeff i.toNat

theorem extended_add (f g : Polynomial S) (i : ℤ) :
    extended (f + g) i = extended f i + extended g i := by
  by_cases hi : i < 0 <;> simp [extended, hi]

private theorem atom_value (a b : ℕ) (c : S) (i : ℤ) (lo : (a : ℤ) ≤ i) :
    extended (C c * (X ^ a * (1 + X) ^ (2 * b))) i =
      c * ((2 * b).choose (i.toNat - a) : S) := by
  rw [extended, if_neg (by omega), coeff_C_mul, coeff_X_pow_mul',
    if_pos (by omega), coeff_one_add_X_pow]

private theorem atom_outside (a b : ℕ) (c : S) (i : ℤ)
    (ho : i < (a : ℤ) ∨ (a : ℤ) + 2 * b < i) :
    extended (C c * (X ^ a * (1 + X) ^ (2 * b))) i = 0 := by
  by_cases h : i < (a : ℤ)
  · rw [extended]
    split
    · rfl
    · rw [coeff_C_mul, coeff_X_pow_mul', if_neg (by omega), mul_zero]
  · rw [atom_value a b c i (by omega),
      Nat.choose_eq_zero_of_lt (by omega : 2 * b < i.toNat - a), Nat.cast_zero, mul_zero]

private theorem atom_mirror (a b : ℕ) (c : S) :
    Mirror (2 * ((a + b : ℕ) : ℤ))
      (extended (C c * (X ^ a * (1 + X) ^ (2 * b)))) := by
  intro i
  by_cases hi : (a : ℤ) ≤ i ∧ i ≤ (a : ℤ) + 2 * b
  · have eq : (2 * ((a + b : ℕ) : ℤ) - i).toNat - a = 2 * b - (i.toNat - a) := by
      omega
    rw [atom_value a b c _ (by omega), atom_value a b c i hi.1, eq,
      Nat.choose_symm (by omega : i.toNat - a ≤ 2 * b)]
  · rw [atom_outside a b c _ (by omega), atom_outside a b c i (by omega)]

theorem piece_mirror {n : ℕ} {f : Polynomial S} (h : Piece n f) :
    Mirror (2 * (n : ℤ)) (extended f) := by
  induction h with
  | atom a b c => exact atom_mirror a b c
  | zero n =>
    intro i
    simp [extended]
  | add _ _ ih ik =>
    intro i
    rw [extended_add, extended_add, ih i, ik i]

theorem piece_mul {n m : ℕ} {f g : Polynomial S} (hf : Piece n f) (hg : Piece m g) :
    Piece (n + m) (f * g) := by
  induction hf with
  | zero n =>
    rw [zero_mul]
    exact Piece.zero _
  | add _ _ ih ik =>
    rw [add_mul]
    exact Piece.add ih ik
  | atom a b c =>
    induction hg with
    | zero m =>
      rw [mul_zero]
      exact Piece.zero _
    | add _ _ ih ik =>
      rw [mul_add]
      exact Piece.add ih ik
    | atom d e w =>
      rw [show a + b + (d + e) = a + d + (b + e) by omega]
      convert Piece.atom (a + d) (b + e) (c * w) using 1
      rw [map_mul, show 2 * (b + e) = 2 * b + 2 * e by omega, pow_add, pow_add]
      ring

#print axioms extended_add
#print axioms piece_mirror
#print axioms piece_mul

end Wang.ShiftBasis
