import GroupedVanish
import QuotientMirror

/-! Exact extraction of the low half in a ring with t^(b+1) = 0.
The tail is finite and implements expansion of 1/(1-a/v) at infinity. -/
noncomputable section
namespace Wang.TraceTail
open Polynomial Wang.TraceSpecialization Wang.WordEncoding Wang.UniversalGap
  Wang.GroupedVanish
set_option maxHeartbeats 1300000
variable {S : Type*} [CommRing S]

def strip : ℕ → Polynomial S → Polynomial S
  | 0, P => P
  | k+1, P => (strip k P).divX

theorem strip_coeff (k : ℕ) (P : Polynomial S) (i : ℕ) :
    (strip k P).coeff i = P.coeff (i+k) := by
  induction k generalizing i with
  | zero => simp [strip]
  | succ k ih =>
    rw [strip, coeff_divX, ih, show i+1+k=i+(k+1) by omega]

def tail (a : S) (k : ℕ) (P : Polynomial S) : S := (strip k P).eval a

theorem tail_add (a : S) (k : ℕ) (P Q : Polynomial S) :
    tail a k (P+Q) = tail a k P + tail a k Q := by
  have h : strip k (P+Q) = strip k P + strip k Q := by
    ext i
    simp only [strip_coeff,coeff_add]
  simp only [tail,h,eval_add]

theorem tail_mul (a c : S) (k : ℕ) (P : Polynomial S) :
    tail a k (C c * P) = c * tail a k P := by
  have h : strip k (C c * P) = C c * strip k P := by
    ext i
    simp only [strip_coeff,coeff_C_mul]
  simp only [tail,h,eval_mul,eval_C]

theorem tail_shift (a : S) (k : ℕ) (P : Polynomial S) :
    tail a (k+1) (X * P) = tail a k P := by
  have h : strip (k+1) (X*P) = strip k P := by
    ext i
    rw [strip_coeff, strip_coeff, ← Nat.add_assoc, coeff_X_mul]
  simp only [tail,h]

theorem tail_step (a : S) (k : ℕ) (P : Polynomial S) :
    tail a k P = a * tail a (k+1) P + P.coeff k := by
  have h := congrArg (Polynomial.eval a) (X_mul_divX_add (strip k P))
  rw [eval_add,eval_mul,eval_X,eval_C,strip_coeff,zero_add] at h
  exact h.symm

theorem tail_grouped (a z t : S) (b l m : ℕ) (ht : t^(b+1) = 0) :
    tail a (b+2) (grouped z t l m) = 0 := by
  have h : strip (b+2) (grouped z t l m) = 0 := by
    ext i
    rw [strip_coeff,coeff_zero, show i+(b+2)=b+1+i+1 by omega]
    obtain ⟨c,hc⟩ := grouped_padding z t l m (b+1+i)
    rw [hc,pow_add,ht,zero_mul,zero_mul]
  simp [tail,h]

theorem cancel_tail (a D : S) (b : ℕ) (G Y Q : Polynomial S)
    (hg : tail a (b+2) G = 0)
    (he : Y + C (D*a) * (X*Q) = G + C D * (X*(X*Q))) :
    tail a (b+2) Y = D * Q.coeff b := by
  have h := congrArg (tail a (b+2)) he
  rw [tail_add,tail_add,tail_mul,tail_mul,tail_shift,tail_shift,tail_shift,hg,
      tail_step a b Q] at h
  linear_combination h

def primed (z t : S) (ys : List Bool) : Polynomial S :=
  (word (primedA (C z) (C t) X) (primedB (C z) (C t) X) ys).trace

def quotient (z t : S) (Q : Triple) : Polynomial S :=
  value (commonTrace (C z)) (commonDet (C z) (C t) X)
    (mixedTrace (C z) (C t) X) Q

theorem low_half (ys : List Bool) {Q : Triple} (h : Represents (sorted ys) ys Q)
    (z t a : S) (b : ℕ) (ht : t^(b+1) = 0)
    (ha : a*(1-t)^2 = (z-1)^2) :
    tail a (b+2) (primed z t ys) = (1-t^2)^2 * (quotient z t Q).coeff b := by
  let G := grouped z t (ys.count true) (ys.count false)
  apply cancel_tail a _ b G _ _ (tail_grouped a z t b _ _ ht)
  have hg : G - primed z t ys = X * (1 + C t)^2 *
      ((C z-1)^2 - X*(1-C t)^2) * quotient z t Q :=
    primed_gap (encoded_gap h (C z) (C t) X)
  have hx := congrArg (C : S →+* Polynomial S) ha
  simp only [map_mul,map_pow,map_sub,map_one] at hx ⊢
  rw [← hx] at hg
  linear_combination -hg

#print axioms strip_coeff
#print axioms tail_grouped
#print axioms cancel_tail
#print axioms low_half
end Wang.TraceTail
