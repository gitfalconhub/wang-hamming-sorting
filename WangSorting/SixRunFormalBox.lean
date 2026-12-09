import WangSorting.SixRunFormalSign
import WangSorting.TraceBridge
import WangSorting.SixRunAlgebra

namespace WangSorting.SixRunFormal

noncomputable section
open Polynomial Finset WangSorting.TraceBridge WangSorting.SixRun

abbrev T : Enumerator := C (X : Polynomial ℤ)
abbrev Q : Enumerator := X

/-- An empty radius contributes zero for a negative signed index. -/
def boxZ (k : Nat) (z : ℤ) (p : Enumerator) : ℤ :=
  if z < 0 then 0 else box k z.toNat p

@[simp] theorem boxZ_nat (k d : Nat) (p : Enumerator) : boxZ k (d:ℤ) p = box k d p := by
  simp [boxZ]

theorem boxZ_add (k : Nat) (z : ℤ) (p r : Enumerator) :
    boxZ k z (p+r) = boxZ k z p + boxZ k z r := by
  simp only [boxZ, map_add]; split_ifs <;> simp

theorem boxZ_sub (k : Nat) (z : ℤ) (p r : Enumerator) :
    boxZ k z (p-r) = boxZ k z p - boxZ k z r := by
  simp only [boxZ, map_sub]; split_ifs <;> simp

theorem boxZ_q (k : Nat) (z : ℤ) (p : Enumerator) :
    boxZ k z (Q*p) = boxZ k (z-1) p := by
  by_cases hz : z<0
  · simp [boxZ,hz,show z-1<0 by omega]
  obtain ⟨d,rfl⟩ : ∃ d : Nat, z=(d:ℤ) := ⟨z.toNat,by omega⟩
  rw [boxZ_nat]
  cases d with
  | zero => simpa [boxZ,Q] using box_X_pow_mul_zero k 0 1 (by decide) p
  | succ d =>
    rw [show ((d+1:Nat):ℤ)-1=d by omega,boxZ_nat,box_apply,box_apply,sum_range_succ']
    simp [Q]

theorem boxZ_qpow (k : Nat) (z : ℤ) (h : Nat) (p : Enumerator) :
    boxZ k z (Q^h*p) = boxZ k (z-h) p := by
  induction h generalizing z with
  | zero => simp
  | succ h ih => rw [pow_succ',mul_assoc,boxZ_q,ih]; congr 1; omega

theorem boxZ_interval (k h : Nat) (z : ℤ) (p : Enumerator) :
    boxZ k z (interval Q (h+1)*p) = window h (fun u => boxZ k u p) z := by
  induction h with
  | zero => simp [interval,window]
  | succ h ih =>
    change boxZ k z ((interval Q (h+1)+Q^(h+1))*p) = _
    rw [add_mul,boxZ_add,ih,boxZ_qpow]
    simp [window,sum_range_succ]

theorem boxZ_tpow (k m : Nat) (z : ℤ) (p : Enumerator) :
    boxZ k z (T^m*p) = if m ≤ k then boxZ (k-m) z p else 0 := by
  by_cases hz : z<0
  · simp [boxZ,hz]
  simp only [boxZ,if_neg hz,box_apply]
  by_cases hm : m≤k
  · simp only [if_pos hm]
    apply sum_congr rfl
    intro r _
    simp only [T,← map_pow,coeff_C_mul]
    rw [show k+1=m+(k-m+1) by omega,sum_range_add]
    have low : (∑ j ∈ range m, ((X:Polynomial ℤ)^m*p.coeff r).coeff j)=0 := by
      apply sum_eq_zero; intro j hj
      simp [coeff_X_pow_mul', Nat.not_le.mpr (mem_range.mp hj)]
    rw [low,zero_add]
    apply sum_congr rfl; intro j hj
    rw [Nat.add_comm,coeff_X_pow_mul]
  · simp only [if_neg hm]
    apply sum_eq_zero; intro r hr
    apply sum_eq_zero; intro j hj
    have := mem_range.mp hj
    simp [T,← map_pow,coeff_C_mul,coeff_X_pow_mul', show ¬m≤j by omega]

/-- The signed cutoff profiles for all even k satisfy the mirror condition. -/
def Good (n : Nat) (p : Enumerator) : Prop :=
  ∀ k : Nat, k%2=0 → MirrorSign ((n:ℤ)-1) (fun z => boxZ k z p)

theorem good_zero (n : Nat) : Good n 0 := by
  intro k hk
  simpa [boxZ] using mirrorSign_zero ((n:ℤ)-1)

theorem good_add {n : Nat} {p r : Enumerator} (hp : Good n p) (hr : Good n r) :
    Good n (p+r) := by
  intro k hk
  simpa [boxZ_add] using (hp k hk).add (hr k hk)

theorem good_interval {n : Nat} {p : Enumerator} (hp : Good n p) (h : Nat) :
    Good (n+h) (interval Q (h+1)*p) := by
  intro k hk
  simpa [boxZ_interval, Nat.cast_add, sub_add_eq_add_sub] using (hp k hk).window h

theorem good_qpow {n : Nat} {p : Enumerator} (hp : Good n p) (h : Nat) :
    Good (n+2*h) (Q^h*p) := by
  intro k hk
  simpa [boxZ_qpow, Nat.cast_add, Nat.cast_mul, sub_add_eq_add_sub] using (hp k hk).shift (h:ℤ)

theorem good_tpow {n : Nat} {p : Enumerator} (hp : Good n p) (h : Nat) (hh : h%2=0) :
    Good n (T^h*p) := by
  intro k hk
  by_cases hl : h≤k
  · simpa [boxZ_tpow,hl] using hp (k-h) (by omega)
  · simpa [boxZ_tpow,hl] using mirrorSign_zero ((n:ℤ)-1)

theorem good_shift {n : Nat} {p : Enumerator} (hp : Good n p) (h : Nat) :
    Good (n+h+2) ((Q*T^2*interval Q (h+1))*p) := by
  have hh := good_qpow (good_tpow (good_interval hp h) 2 (by decide)) 1
  simpa [mul_assoc] using hh

end
end WangSorting.SixRunFormal
