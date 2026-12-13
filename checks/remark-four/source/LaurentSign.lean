import OriginalCertificate
import Mathlib.Algebra.Polynomial.Laurent

/-! Clearing Laurent offsets and extracting the nonnegative difference,
including the odd-length midpoint. The actual Band hypothesis is the
remaining sign problem. -/
noncomputable section
namespace Wang.LaurentSign
open Polynomial WangSorting.IntervalCone WangSorting.JointWeights
  Wang.PathSums Wang.OriginalCertificate Wang.UniversalGap WangSorting
set_option maxHeartbeats 1600000
abbrev P := Polynomial ℤ
abbrev L := LaurentPolynomial ℤ
def z : L := toLaurent (X : P)
def v : L := LaurentPolynomial.T (-1)

theorem inv : v*z=1 := by
  rw [z, v, toLaurent_X, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

theorem pos_pow (k : ℕ) : Pos (1:P) X (2*k) (X^k) := by
  induction k with
  | zero => simp [Pos.one]
  | succ k ih => rw [Nat.mul_succ, pow_succ]; exact Pos.mul ih Pos.zed

def Clear (i : ℤ) (p : L) : Prop :=
  ∃ (m n : ℕ) (f : P), (n:ℤ)=i+2*m ∧ Pos (1:P) X n f ∧ toLaurent f = z^m*p

theorem clear_zero (i : ℤ) : Clear i 0 := by
  let m := (-i).toNat
  exact ⟨m,(i+2*m).toNat,0,by dsimp [m]; omega,Pos.zero _, by simp⟩

theorem cleared {i : ℤ} {p : L} (h : Band z v i p) : Clear i p := by
  induction h with
  | zero i => exact clear_zero i
  | geom n =>
    cases n with
    | zero => simp [geom,clear_zero]
    | succ n =>
      refine ⟨0,n,geom X (n+1),by omega,Pos.geom n,?_⟩
      simp [geom, z]
  | shift j =>
    exact ⟨0,2*j,X^j,by omega,pos_pow j,by simp [z]⟩
  | back j =>
    refine ⟨j,0,1,by omega,Pos.one,?_⟩
    rw [← mul_pow,mul_comm z v,inv,one_pow,map_one]
  | @mul i j x y _ _ hx hy =>
    obtain ⟨a,n,f,hn,hf,he⟩ := hx
    obtain ⟨b,m,g,hm,hg,hq⟩ := hy
    refine ⟨a+b,n+m,f*g,by omega,Pos.mul hf hg,?_⟩
    rw [map_mul,he,hq,pow_add]
    ring
  | @add i x y _ _ hx hy =>
    obtain ⟨a,n,f,hn,hf,he⟩ := hx
    obtain ⟨b,m,g,hm,hg,hq⟩ := hy
    refine ⟨a+b,2*b+n,X^b*f+X^a*g,by omega,?_,?_⟩
    · apply Pos.add (Pos.mul (pos_pow b) hf)
      rw [show 2*b+n=2*a+m by omega]
      exact Pos.mul (pos_pow a) hg
    · rw [map_add,map_mul,map_mul,he,hq,map_pow,map_pow,pow_add]
      change z^b * (z^a*x) + z^a*(z^b*y) = _
      ring

theorem rows_sign {n : ℕ} {p : P} (hp : Rows (1:P) X n p)
    (h : ℕ) (hh : 2*h ≤ n+1) :
    0 ≤ ((1-X)*p).coeff h := by
  induction hp with
  | zero => simp
  | atom j a r =>
    have e : (1-X)*((1:P)^j * X^a * geom X (r+1)) =
        X^a - X^(a+(r+1)) := by
      rw [one_pow,one_mul,mul_left_comm,geom_delta,pow_add]
      ring
    rw [e,coeff_sub,coeff_X_pow,coeff_X_pow,if_neg (show h ≠ a+(r+1) by omega),sub_zero]
    split_ifs <;> omega
  | add _ _ hx hy =>
    rw [mul_add,coeff_add]
    exact add_nonneg (hx hh) (hy hh)

theorem band_sign {p : P} {i : ℤ} (hp : Band z v i (toLaurent p))
    (h : ℕ) (hh : 2*(h:ℤ) ≤ i+1) :
    0 ≤ ((1-X)*p).coeff h := by
  obtain ⟨m,n,f,hn,hf,he⟩ := cleared hp
  have e : f = X^m*p := by
    apply toLaurent_injective
    rw [he,map_mul,map_pow,z]
  rw [e] at hf
  have hs := rows_sign (to_rows hf) (h+m) (by omega)
  rwa [mul_left_comm,coeff_X_pow_mul] at hs

theorem original_of_band (ys : List Bool) (b h : ℕ)
    (proper : 2*h < ys.length)
    (hp : Band z v ((ys.length:ℤ)-2) (toLaurent (certificate ys b))) :
    WangEight.Original.volume ys.length (2*b+2) h (asWord ys) ≤
      WangEight.Original.volume (sorted ys).length (2*b+2) h (asWord (sorted ys)) := by
  rw [original_iff ys (by omega) b h]
  exact band_sign hp h (by omega)

open Wang.JointTrace Wang.TraceRebuild

def joint (ys : List Bool) (b : ℕ) : L :=
  conv (initial z v) (fun i => toLaurent ((extracted ys (X:P) b).coeff i)) b

theorem joint_eq (ys : List Bool) (b : ℕ) :
    toLaurent (certificate ys b) = z^(b+1) * joint ys b := by
  rw [joint, ← weighted_conv _ z v inv, certificate, weighted, weighted]
  simp [geom, z]

/-- This is the exact remaining Laurent inequality required per center and
cutoff. The joint polynomial does not depend on the radius. -/
theorem original_all_radii (ys : List Bool) (b : ℕ)
    (hp : Band z v ((ys.length:ℤ) - (2*(b:ℤ)+4)) (joint ys b)) :
    ∀ h : ℕ, 2*h < ys.length →
    WangEight.Original.volume ys.length (2*b+2) h (asWord ys) ≤
      WangEight.Original.volume (sorted ys).length (2*b+2) h (asWord (sorted ys)) := by
  intro h proper
  apply original_of_band ys b h proper
  rw [joint_eq]
  have hx := Band.mul (Band.shift (z:=z) (v:=v) (b+1)) hp
  convert hx using 1
  omega

#print axioms joint_eq
#print axioms original_all_radii
#print axioms inv
#print axioms cleared
#print axioms rows_sign
#print axioms band_sign
#print axioms original_of_band

end Wang.LaurentSign
