import WangSorting.SixRunFormalBox
import WangSorting.SixRunFormalVolume
import WangSorting.SixRunFormalNeutral

namespace WangSorting.SixRunFormal
noncomputable section
open Polynomial Finset WangSorting.TraceBridge WangSorting.SixRun

/-- Set the inner change-count variable to zero while preserving the outer Hamming variable. -/
def flat : Enumerator →+* Enumerator :=
  mapRingHom ((C : ℤ →+* Polynomial ℤ).comp (evalRingHom 0))

@[simp] theorem flat_Q : flat Q = Q := by simp [Q,flat]
@[simp] theorem flat_T : flat T = 0 := by simp [T,flat]

theorem boxZ_flat (k : Nat) (z : ℤ) (p : Enumerator) :
    boxZ k z (flat p) = boxZ 0 z p := by
  by_cases hz : z<0
  · simp [boxZ,hz]
  simp only [boxZ, if_neg hz,box_apply]
  apply sum_congr rfl
  intro r hr
  simp [flat,coeff_map,coeff_zero_eq_eval_zero]
  have hc (x : ℤ) : (x : Polynomial ℤ) = C x := by
    simpa only [Int.cast_id] using (map_intCast (C : ℤ →+* Polynomial ℤ) x).symm
  rw [hc, sum_eq_single 0]
  · exact coeff_C_zero
  · intro j _ hj; simp only [coeff_C,if_neg hj]
  · simp

theorem pure_box (k : Nat) (z : ℤ) {p : Enumerator} (hp : flat p=p) :
    boxZ k z p = boxZ 0 z p := by
  simpa [hp] using boxZ_flat k z p

/-- An isolated even change degree contributes at precisely its own even cutoff. -/
theorem isolated_box (j k : Nat) (hj : j%2=0) (hk : k%2=0) (z : ℤ) {p : Enumerator} (hp : flat p=p) :
    boxZ k z ((1-T^2)*T^j*p) = if k=j then boxZ 0 z p else 0 := by
  rw [show (1-T^2)*T^j*p = T^j*p - T^(j+2)*p by rw [pow_add]; ring,boxZ_sub,boxZ_tpow,boxZ_tpow]
  by_cases hjk : j≤k
  · by_cases hg : j+2≤k
    · simp [hjk,hg,show k≠j by omega,pure_box _ _ hp]
    · have : k=j := by omega
      subst k; simp [hg]
  · simp [hjk,show ¬j+2≤k by omega,show k≠j by omega]

theorem good_isolated (n j : Nat) (hj : j%2=0) {p : Enumerator} (hp : flat p=p)
    (hs : MirrorSign ((n:ℤ)-1) (fun z => boxZ 0 z p)) :
    Good n ((1-T^2)*T^j*p) := by
  intro k hk
  by_cases h : k=j
  · subst k; simpa [isolated_box j j hj hj _ hp] using hs
  · simpa [isolated_box j k hj hk _ hp,h] using mirrorSign_zero ((n:ℤ)-1)

theorem flat_interval (q : Enumerator) (n : Nat) : flat (interval q n)=interval (flat q) n := by
  induction n with
  | zero => simp [interval]
  | succ n ih => simp only [interval,map_add,map_pow,ih]

theorem flat_fundamental (t q : Enumerator) (n : Nat) :
    flat (fundamental t q n) = fundamental (flat t) (flat q) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fundamental]
  | one => simp [fundamental]
  | more n ih ih' => simp only [fundamental,map_add,map_sub,map_one,map_mul,map_pow,ih,ih']

/-- The raw two-change slice of the full trace formula is exactly the first neutral coefficient. -/
theorem lower_slice (a b c d e f : Nat) :
    flat ((1-T^2)*(1-Q)^2*(1+Q)^2*scalarGap T Q a b c d e f) =
      (1-Q)^2*neutralTwo Q a b c d e f := by
  unfold scalarGap neutralTwo fourTerms fiveTerms
  simp only [map_add,map_sub,map_pow,map_mul,map_one,map_ofNat,flat_Q,flat_T,flat_fundamental,
    fundamental_zero,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,zero_mul,add_zero,
    sub_zero,one_mul]
  ring

theorem pure_two (a b c d e f : Nat) :
    flat ((1-Q)^2*neutralTwo Q a b c d e f) = (1-Q)^2*neutralTwo Q a b c d e f := by
  unfold neutralTwo fourTerms fiveTerms
  simp only [map_sub,map_mul,map_one,map_pow,flat_Q,map_add,map_ofNat,flat_interval]

theorem original_box_two (a b c d e f dH : Nat) :
    let xs := runBits (runs a b c d e f)
    box 0 dH ((1-Q)^2*neutralTwo Q a b c d e f) =
      (WangEight.Original.volume (sortedWord xs).length 2 dH (asWord (sortedWord xs)) : ℤ) -
      (WangEight.Original.volume xs.length 2 dH (asWord xs) : ℤ) := by
  dsimp only
  rw [original_volume_formula _ _ _ _ _ _ _ _ (by decide)]
  let p := (1-T^2)*(1-Q)^2*(1+Q)^2*scalarGap T Q a b c d e f
  rw [show (1-T^2)*(1-Q)^2*T^2*(1+Q)^2*scalarGap T Q a b c d e f = T^2*p by dsimp [p]; ring]
  rw [← boxZ_nat, ← boxZ_nat 2, boxZ_tpow]
  simpa [p,lower_slice] using boxZ_flat 0 (dH:ℤ) p

end
end WangSorting.SixRunFormal
