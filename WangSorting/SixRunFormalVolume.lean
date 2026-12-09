import WangSorting.SixRunFormal
import WangSorting.SixRunFormalPowers
import WangSorting.Insertion

namespace WangSorting.SixRunFormal

open WangSorting.TraceBridge WangSorting.RunDifferences
variable {R : Type*} [CommRing R]

/-- Six nonempty alternating runs, with length parameters one less than their lengths. -/
def runs (a b c d e f : Nat) : List (Bool × Nat) :=
  [(true,a+1),(false,b+1),(true,c+1),(false,d+1),(true,e+1),(false,f+1)]

/-- The same six powers reordered into the sorted word. -/
def grouped (a b c d e f : Nat) : List (Bool × Nat) :=
  [(true,a+1),(true,c+1),(true,e+1),(false,b+1),(false,d+1),(false,f+1)]

theorem grouped_is_sorted (a b c d e f : Nat) :
    runBits (grouped a b c d e f) = sortedWord (runBits (runs a b c d e f)) := by
  have sorted (A B C D E F : Nat) :
      runBits [(true,A),(true,C),(true,E),(false,B),(false,D),(false,F)] =
        sortedWord (runBits [(true,A),(false,B),(true,C),(false,D),(true,E),(false,F)]) := by
    simp [runBits, sortedWord, List.count_replicate, -List.replicate_append_replicate, List.replicate_add, List.append_assoc]
  exact sorted (a+1) (b+1) (c+1) (d+1) (e+1) (f+1)

/-- The explicit signed polynomial, retaining contributions of four, five and six
matrix factors, before multiplication by the common trace factor. -/
def scalarGap (t q : R) (a b c d e f : Nat) : R :=
  let A := fun j => fundamental t q (j+1)
  let B := fun j => q*(t^2-1)*fundamental t q j
  fourTerms (A a) (A b) (A c) (A d) (A e) (A f) (B a) (B b) (B c) (B d) (B e) (B f) +
  (1+q)*fiveTerms (A a) (A b) (A c) (A d) (A e) (A f) (B a) (B b) (B c) (B d) (B e) (B f) +
  (1+4*q+q^2+t^2*(1+q^2))*(A a*A b*A c*A d*A e*A f)

/-- Full two-variable trace difference, for six independently unbounded lengths. -/
theorem trace_all_lengths (t q : R) (a b c d e f : Nat) :
    Matrix.trace (runProduct t q (grouped a b c d e f)) -
      Matrix.trace (runProduct t q (runs a b c d e f)) =
    (1-t^2)*(1-q)^2*t^2*(1+q)^2*scalarGap t q a b c d e f := by
  simp only [runProduct,grouped,runs,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have h := (six_affine_trace true t q
      (fundamental t q (a+1)) (fundamental t q (b+1)) (fundamental t q (c+1)) (fundamental t q (d+1)) (fundamental t q (e+1)) (fundamental t q (f+1))
      (q*(t^2-1)*fundamental t q a) (q*(t^2-1)*fundamental t q b) (q*(t^2-1)*fundamental t q c) (q*(t^2-1)*fundamental t q d) (q*(t^2-1)*fundamental t q e) (q*(t^2-1)*fundamental t q f))
  simp only [Bool.not_true] at h
  rw [← power_fundamental true t q a, ← power_fundamental false t q b,
    ← power_fundamental true t q c, ← power_fundamental false t q d,
    ← power_fundamental true t q e, ← power_fundamental false t q f] at h
  simpa only [traceGap,scalarGap,mul_assoc] using h

open Polynomial

/-- Original Wang word counts at every even cutoff and radius equal the boxed
coefficients of the explicit six-run polynomial. -/
theorem original_volume_formula (a b c d e f k dH : Nat) (hk : k%2=0) :
    let xs := runBits (runs a b c d e f)
    let T : Enumerator := C (X : Polynomial ℤ)
    let Q : Enumerator := X
    (WangEight.Original.volume (sortedWord xs).length k dH (asWord (sortedWord xs)) : ℤ) -
      (WangEight.Original.volume xs.length k dH (asWord xs) : ℤ) =
      box k dH ((1-T^2)*(1-Q)^2*T^2*(1+Q)^2*scalarGap T Q a b c d e f) := by
  dsimp only
  rw [← grouped_is_sorted]
  have hg : 0 < (runBits (grouped a b c d e f)).length := by simp [runBits,grouped]
  have hw : 0 < (runBits (runs a b c d e f)).length := by simp [runBits,runs]
  rw [← even_run_volume _ hg _ _ hk, ← even_run_volume _ hw _ _ hk,
    ← map_sub, trace_all_lengths]

end WangSorting.SixRunFormal
