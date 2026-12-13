import IntervalCone

/-! The weight propagation in Part I of the grouping argument.
The index on Band is twice the center. Its rules generate sums of products of
intervals and integral translations when z and v are inverse Laurent monomials.
The parity argument is independent of the coefficient ring. -/

namespace WangSorting.JointWeights
open WangSorting.IntervalCone Finset
set_option maxHeartbeats 1300000
variable {R : Type*} [CommRing R]

inductive Band (z v : R) : ℤ → R → Prop
  | zero (k : ℤ) : Band z v k 0
  | geom (n : ℕ) : Band z v ((n : ℤ) - 1) (IntervalCone.geom z n)
  | shift (j : ℕ) : Band z v (2 * (j : ℤ)) (z^j)
  | back (j : ℕ) : Band z v (-2 * (j : ℤ)) (v^j)
  | mul {k l : ℤ} {x y : R} : Band z v k x → Band z v l y → Band z v (k+l) (x*y)
  | add {k : ℤ} {x y : R} : Band z v k x → Band z v k y → Band z v k (x+y)

def Good (C : R → Prop) (step : ℕ) (W : ℕ → R) : Prop :=
  (∀ i, C (W i)) ∧ ∀ i, C (W (i+step) - W i)

def lower (j : ℕ) := 2 * (j / 2) + 2
def upper (j : ℕ) := 2 * ((j+1) / 2) + 2

def initial (z v : R) (j : ℕ) :=
  v^(j+1) * (geom z (lower j) * geom z (upper j))

theorem grow (z : R) (a b : ℕ) :
    geom z (a+2) * geom z (b+2) - z^2 * (geom z a * geom z b) =
    geom z 2 * geom z (a+b+2) := by
  rw [geom_product z (a+1) (b+1), geom_product z a b,
      geom_product z 1 (a+b+1), geom_one]
  rw [show a+1+(b+1)+1 = 1+(a+b+1)+1 by omega]
  ring

theorem initial_difference (z v : R) (h : v*z = 1) (j : ℕ) :
    initial z v (j+2) - initial z v j =
      v^(j+3) * (geom z 2 * geom z (lower j + upper j + 2)) := by
  have hl : lower (j+2) = lower j + 2 := by unfold lower; omega
  have hu : upper (j+2) = upper j + 2 := by unfold upper; omega
  have hv : v^(j+3) * z^2 = v^(j+1) := by
    rw [show j+3=j+1+2 by omega, pow_add, mul_assoc, ← mul_pow, h, one_pow, mul_one]
  unfold initial
  rw [hl, hu, ← grow, mul_sub, ← mul_assoc (v^(j+3)) (z^2), hv]

theorem initial_good (z v : R) (h : v*z = 1) :
    Good (Band z v 0) 2 (initial z v) := by
  constructor
  · intro j
    unfold initial
    have hx := Band.mul (Band.back (z:=z) (v:=v) (j+1))
      (Band.mul (Band.geom (lower j)) (Band.geom (upper j)))
    convert hx using 1
    unfold lower upper
    omega
  · intro j
    rw [initial_difference z v h]
    have hx := Band.mul (Band.back (z:=z) (v:=v) (j+3))
      (Band.mul (Band.geom 2) (Band.geom (lower j + upper j + 2)))
    convert hx using 1
    unfold lower upper
    omega

/-- Coefficients of the quotient by 1 + t. -/
def alt (W : ℕ → R) : ℕ → R
  | 0 => W 0
  | j+1 => W (j+1) - alt W j

theorem alt_succ (W : ℕ → R) (j : ℕ) :
    alt W (j+1) + alt W j = W (j+1) := by
  rw [alt, sub_add_cancel]

theorem alt_jump (W : ℕ → R) (j : ℕ) :
    alt W (j+2) - alt W j = W (j+2) - W (j+1) := by
  rw [alt, alt]
  abel

variable {C : R → Prop} {W : ℕ → R}

theorem alt_good (add : ∀ {a b}, C a → C b → C (a+b))
    (h : Good C 1 W) : Good C 2 (alt W) := by
  have jump (j : ℕ) : C (alt W (j+2) - alt W j) := by
    rw [alt_jump]
    exact h.2 (j+1)
  refine ⟨?_, jump⟩
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => exact h.1 0
    | 1 => exact h.2 0
    | j+2 =>
      have hx := add (jump j) (ih j (by omega))
      rwa [sub_add_cancel] at hx

theorem stride_good (h : Good C 2 W) (ε : ℕ) :
    Good C 1 (fun i => W (2*i+ε)) := by
  refine ⟨fun i => h.1 _, ?_⟩
  intro i
  dsimp
  rw [show 2*(i+1)+ε = 2*i+ε+2 by omega]
  exact h.2 _

theorem good_two (add : ∀ {a b}, C a → C b → C (a+b)) (h : Good C 1 W) :
    Good C 2 W := by
  refine ⟨h.1, fun i => ?_⟩
  have hx := add (h.2 (i+1)) (h.2 i)
  rwa [sub_add_sub_cancel] at hx

theorem fold_good (add : ∀ {a b}, C a → C b → C (a+b))
    (odd : Bool) (h : Good C (if odd then 1 else 2) W) (ε : ℕ) :
    let V := if odd then alt W else W
    let U := fun i => V (2*i+ε)
    Good C 1 U ∧ Good C 2 U := by
  have hv : Good C 2 (if odd then alt W else W) := by
    cases odd
    · exact h
    · exact alt_good add h
  exact ⟨stride_good hv ε, good_two add (stride_good hv ε)⟩

/-- The finite convolution after replacing t by t² in the second factor. -/
def conv (A P : ℕ → R) (e : ℕ) := ∑ i ∈ range (e+1), A (e-i) * P i

def double (P : ℕ → R) (i : ℕ) := if i % 2 = 0 then P (i/2) else 0

theorem stride_conv (A P : ℕ → R) (h ε : ℕ) (he : ε ≤ 1) :
    conv A (double P) (2*h+ε) = conv (fun i => A (2*i+ε)) P h := by
  unfold conv
  let S := (range (h+1)).image (fun i : ℕ => 2*i)
  have sub : S ⊆ range (2*h+ε+1) := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    simp only [mem_range] at *
    omega
  rw [← sum_subset sub]
  · unfold S
    rw [sum_image (by intro i _ j _ hij; dsimp at hij; omega)]
    refine sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    rw [show 2*h+ε-2*i = 2*(h-i)+ε by omega]
    simp [double]
  · intro i hi hn
    have hx : i % 2 ≠ 0 := by
      intro hz
      apply hn
      exact mem_image.mpr ⟨i/2, mem_range.mpr (by simp only [mem_range] at hi; omega), by omega⟩
    simp [double,hx]

#print axioms grow
#print axioms initial_difference
#print axioms initial_good
#print axioms alt_succ
#print axioms alt_jump
#print axioms alt_good
#print axioms stride_good
#print axioms good_two
#print axioms fold_good
#print axioms stride_conv
end WangSorting.JointWeights
