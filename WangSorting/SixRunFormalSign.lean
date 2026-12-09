import Mathlib.Tactic

namespace WangSorting.SixRunFormal

open Finset

/-- A signed profile is nonnegative on the left of its center and antisymmetric
about that center. The argument n is twice the center and may be negative. -/
structure MirrorSign (n : ℤ) (f : ℤ → ℤ) : Prop where
  reflect : ∀ z, f (n-z) = -f z
  left : ∀ z, 2*z ≤ n → 0 ≤ f z

def window (h : Nat) (f : ℤ → ℤ) (z : ℤ) : ℤ :=
  ∑ i ∈ range (h+1), f (z-i)

/-- Convolution of a reflected signed profile with a discrete interval preserves
its left-half sign. Overlap with the other half cancels in reflected pairs. -/
theorem MirrorSign.window {n : ℤ} {f : ℤ → ℤ} (p : MirrorSign n f) (h : Nat) :
    MirrorSign (n+h) (window h f) := by
  constructor
  · intro z
    unfold SixRunFormal.window
    rw [← sum_neg_distrib, ← sum_range_reflect (fun i : Nat => f (n+↑h-z-↑i))]
    apply sum_congr rfl
    intro i hi
    have hip := mem_range.mp hi
    rw [show n+(h:ℤ)-z-((h+1-1-i : Nat):ℤ)=n-(z-i) by omega, p.reflect]
  · intro z hz
    unfold SixRunFormal.window
    by_cases hc : 2*z ≤ n
    · exact sum_nonneg fun i _ => p.left _ (by omega)
    let c := (2*z-n).toNat
    have hc' : (c : ℤ) = 2*z-n := by dsimp [c]; omega
    have ch : c ≤ h := by omega
    have pairs : (∑ i ∈ range (c+1), f (z-i)) = -(∑ i ∈ range (c+1), f (z-i)) := by
      conv_lhs => rw [← sum_range_reflect]
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      have hip := mem_range.mp hi
      change f (z-((c+1-1-i : Nat):ℤ)) = -f (z-i)
      rw [show z-((c+1-1-i : Nat):ℤ)=n-(z-i) by omega,p.reflect]
    rw [show h+1=(c+1)+(h-c) by omega,sum_range_add]
    have eqzero : (∑ i ∈ range (c+1), f (z-i))=0 := by omega
    rw [eqzero,zero_add]
    exact sum_nonneg fun i _ => p.left _ (by push_cast; omega)

theorem MirrorSign.shift {n : ℤ} {f : ℤ → ℤ} (p : MirrorSign n f) (h : ℤ) :
    MirrorSign (n+2*h) (fun z => f (z-h)) := by
  constructor
  · intro z; rw [show n+2*h-z-h=n-(z-h) by ring,p.reflect]
  · intro z hz; exact p.left _ (by omega)

theorem MirrorSign.add {n : ℤ} {f g : ℤ → ℤ} (p : MirrorSign n f) (r : MirrorSign n g) :
    MirrorSign n (fun z => f z + g z) := by
  constructor
  · intro z; rw [p.reflect,r.reflect]; ring
  · intro z hz; exact add_nonneg (p.left z hz) (r.left z hz)

theorem mirrorSign_zero (n : ℤ) : MirrorSign n (fun _ => 0) := by
  constructor <;> simp

end WangSorting.SixRunFormal
