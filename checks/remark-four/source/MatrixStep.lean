import TraceSpecialization

/-!
# Reducing products of two 2 × 2 matrices

The entrywise identities use the actual traces and determinants. The last
three lemmas name just the scalar parameters needed at each recurrence step.
No invertibility or restriction on the characteristic is required.
-/

namespace Wang.MatrixStep

open Wang.TraceSpecialization

variable {S : Type*} [CommRing S]

theorem square_raw (A : Mat₂ S) :
    A * A = Matrix.trace A • A - Matrix.det A • (1 : Mat₂ S) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul] <;> ring

theorem swap_raw (A B : Mat₂ S) :
    B * A = (Matrix.trace (A * B) - Matrix.trace A * Matrix.trace B) • (1 : Mat₂ S)
      + (Matrix.trace B • A + Matrix.trace A • B) - A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul] <;> ring

theorem sandwich_raw (A B : Mat₂ S) :
    A * B * A = Matrix.trace (A * B) • A + Matrix.det A • B
      - (Matrix.det A * Matrix.trace B) • (1 : Mat₂ S) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul] <;> ring

theorem square (A : Mat₂ S) {r p : S}
    (hA : Matrix.trace A = r) (hp : Matrix.det A = p) :
    A * A = r • A - p • (1 : Mat₂ S) := by
  simpa only [hA, hp] using square_raw A

theorem swap (A B : Mat₂ S) {r w : S}
    (hA : Matrix.trace A = r) (hB : Matrix.trace B = r)
    (hw : Matrix.trace (A * B) = w) :
    B * A = (w - r^2) • (1 : Mat₂ S) + r • (A + B) - A * B := by
  simpa only [hA, hB, hw, pow_two, smul_add] using swap_raw A B

theorem sandwich (A B : Mat₂ S) {r p w : S}
    (hB : Matrix.trace B = r) (hp : Matrix.det A = p)
    (hw : Matrix.trace (A * B) = w) :
    A * B * A = w • A + p • B - (p * r) • (1 : Mat₂ S) := by
  simpa only [hB, hp, hw] using sandwich_raw A B

#print axioms square_raw
#print axioms swap_raw
#print axioms sandwich_raw
#print axioms square
#print axioms swap
#print axioms sandwich

end Wang.MatrixStep
