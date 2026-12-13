import UniversalGap
import GroupedTrace
import Mathlib.Algebra.Polynomial.Coeff

/-!
For each i, the coefficient of v^(i+1) in the grouped trace is divisible
by t^i.  First t is an arbitrary element of the coefficient ring, and
the polynomial variable X represents v.  The last theorem takes that
coefficient ring to be S[t].

The grouped trace splits as F + G * X.  Each coefficient of degree n
in either F or G is divisible by t^n.  Thus no cancellation of t is
needed, even over rings with zero divisors.
-/

namespace Wang.GroupedVanish

open Polynomial Wang.TraceSpecialization Wang.WordEncoding Wang.GroupedTrace

variable {S : Type*} [CommRing S]

def Padded (t : S) (f : S[X]) : Prop := ∀ n : ℕ, t ^ n ∣ f.coeff n

theorem padded_C (t x : S) : Padded t (C x) := by
  intro n
  cases n with
  | zero => simp
  | succ n => simp

theorem padded_one (t : S) : Padded t 1 := by
  simpa using padded_C t (1 : S)

theorem padded_two (t : S) : Padded t 2 := by
  have h := padded_C t (2 : S)
  rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two] at h
  exact h

theorem padded_tX (t : S) : Padded t (C t * X) := by
  intro n
  cases n with
  | zero => simp
  | succ n =>
    rw [Polynomial.coeff_mul_X]
    cases n with
    | zero => simp
    | succ n => simp

theorem Padded.add {t : S} {f g : S[X]} (hf : Padded t f) (hg : Padded t g) :
    Padded t (f + g) := by
  intro n
  rw [Polynomial.coeff_add]
  exact dvd_add (hf n) (hg n)

theorem Padded.neg {t : S} {f : S[X]} (hf : Padded t f) :
    Padded t (-f) := by
  intro n
  obtain ⟨a, ha⟩ := hf n
  exact ⟨-a, by rw [Polynomial.coeff_neg, ha, mul_neg]⟩

theorem Padded.sub {t : S} {f g : S[X]} (hf : Padded t f) (hg : Padded t g) :
    Padded t (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Padded.mul {t : S} {f g : S[X]} (hf : Padded t f) (hg : Padded t g) :
    Padded t (f * g) := by
  intro n
  rw [Polynomial.coeff_mul]
  apply Finset.dvd_sum
  intro k hk
  have hsum : k.1 + k.2 = n := Finset.mem_antidiagonal.mp hk
  obtain ⟨a, ha⟩ := hf k.1
  obtain ⟨b, hb⟩ := hg k.2
  refine ⟨a * b, ?_⟩
  rw [ha, hb, ← hsum, pow_add]
  ring

theorem padded_coefficients {t : S} {r p : S[X]} (hr : Padded t r)
    (hp : Padded t p) (n : ℕ) :
    Padded t (scale r p n) ∧ Padded t (offset r p n) := by
  induction n with
  | zero =>
    constructor
    · simpa [scale] using padded_C t (0 : S)
    · simpa [offset] using padded_one t
  | succ n ih =>
    rw [scale_succ, offset_succ]
    exact ⟨(hr.mul ih.1).add ih.2, (hp.mul ih.1).neg⟩

theorem padded_affine {t : S} {r p : S[X]} (hr : Padded t r)
    (hp : Padded t p) (a b : ℕ) :
    Padded t (intercept r p a b) ∧ Padded t (slope r p a b) := by
  obtain ⟨ha, ha'⟩ := padded_coefficients hr hp a
  obtain ⟨hb, hb'⟩ := padded_coefficients hr hp b
  unfold intercept slope
  exact ⟨(((ha.mul hb').mul hr).add ((ha'.mul hb).mul hr)).add
    (((padded_two t).mul ha').mul hb'), ha.mul hb⟩

theorem padded_shift {t : S} {f g : S[X]} (hf : Padded t f)
    (hg : Padded t g) (i : ℕ) :
    t ^ i ∣ (f + g * X).coeff (i + 1) := by
  obtain ⟨a, ha⟩ := hf (i + 1)
  obtain ⟨b, hb⟩ := hg i
  refine ⟨t * a + b, ?_⟩
  rw [Polynomial.coeff_add, Polynomial.coeff_mul_X, ha, hb, pow_succ]
  ring

noncomputable def grouped (z t : S) (a b : ℕ) : S[X] :=
  Matrix.trace (word (primedA (C z) (C t) X) (primedB (C z) (C t) X)
    (List.replicate a true ++ List.replicate b false))

/-- Only the explicit v in w = 2p + v(1+t)² can lack a matching factor t. -/
theorem grouped_split (z t : S) (a b : ℕ) :
    ∃ f g : S[X], Padded t f ∧ Padded t g ∧ grouped z t a b = f + g * X := by
  let r : S[X] := commonTrace (C z)
  let p : S[X] := commonDet (C z) (C t) X
  have hr : Padded t r := (padded_one t).add (padded_C t z)
  have hp : Padded t p := (padded_C t z).sub (padded_tX t)
  have ht : Padded t (1 + C t) := (padded_one t).add (padded_C t t)
  obtain ⟨hI, hL⟩ := padded_affine hr hp a b
  refine ⟨intercept r p a b + slope r p a b * (2 * p),
    slope r p a b * ((1 + C t) * (1 + C t)),
    hI.add (hL.mul ((padded_two t).mul hp)), hL.mul (ht.mul ht), ?_⟩
  obtain ⟨hA, hB, hpA, hpB, hw⟩ := primed_invariants (C z) (C t) (X : S[X])
  unfold grouped
  rw [grouped_trace _ _ hA hB hpA hpB a b, hw]
  unfold mixedTrace
  dsimp only [r, p]
  ring

theorem grouped_padding (z t : S) (a b i : ℕ) :
    t ^ i ∣ (grouped z t a b).coeff (i + 1) := by
  obtain ⟨f, g, hf, hg, he⟩ := grouped_split z t a b
  rw [he]
  exact padded_shift hf hg i

/-- The outer X is v, the inner X is t. -/
theorem grouped_padding_poly (z : S) (a b i : ℕ) :
    (X : S[X]) ^ i ∣
      (Matrix.trace (word (primedA (C (C z)) (C X) X) (primedB (C (C z)) (C X) X)
        (List.replicate a true ++ List.replicate b false))).coeff (i + 1) :=
  grouped_padding (C z) X a b i

#print axioms padded_coefficients
#print axioms grouped_split
#print axioms grouped_padding
#print axioms grouped_padding_poly

end Wang.GroupedVanish
