import WangSorting.RunDifferences
import WangSorting.SixRunAlgebra
import WangSorting.TraceBridge

namespace WangSorting.SixRunFormal

open WangSorting.RunDifferences WangSorting.SixRun
variable {R : Type*} [CommRing R]

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

/-- Group all factors of the first color, then those of the opposite color. -/
def traceGap (a b c d e f : Mat R) : R :=
  Matrix.trace (a * c * e * b * d * f) - Matrix.trace (a * b * c * d * e * f)

/-- The six surviving contributions with an adjacent omitted pair. -/
def fourTerms (a b c d e f u v w x y z : R) : R :=
  u*v*c*d*e*f +
  a*v*w*d*e*f +
  a*b*w*x*e*f +
  a*b*c*x*y*f +
  a*b*c*d*y*z +
  u*b*c*d*e*z

/-- Contributions with one factor omitted. -/
def fiveTerms (a b c d e f u v w x y z : R) : R :=
  u*b*c*d*e*f +
  a*v*c*d*e*f +
  a*b*w*d*e*f +
  a*b*c*x*e*f +
  a*b*c*d*y*f +
  a*b*c*d*e*z

/-- Exact sorted-minus-original trace for six alternately colored affine transfer
factors. The scalar components are freely chosen in a commutative ring. -/
theorem six_affine_trace (start : Bool) (t q a b c d e f u v w x y z : R) :
    traceGap
      (a • transfer start t q + u • 1)
      (b • transfer (!start) t q + v • 1)
      (c • transfer start t q + w • 1)
      (d • transfer (!start) t q + x • 1)
      (e • transfer start t q + y • 1)
      (f • transfer (!start) t q + z • 1) =
    (1-t^2) * (1-q)^2 * t^2 * (1+q)^2 *
      (fourTerms a b c d e f u v w x y z + (1+q)*fiveTerms a b c d e f u v w x y z +
        (1+4*q+q^2+t^2*(1+q^2))*(a*b*c*d*e*f)) := by
  simp only [traceGap, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_one, one_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  cases start <;> simp [fourTerms, fiveTerms, transfer, Matrix.trace, Fin.sum_univ_two] <;> ring

end WangSorting.SixRunFormal
