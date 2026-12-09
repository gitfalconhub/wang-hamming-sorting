import WangSorting.SixRunFormalSlice

namespace WangSorting.SixRunFormal
noncomputable section
open Polynomial Finset WangSorting.TraceBridge WangSorting.SixRun

private theorem boxZ_one (z : ℤ) : boxZ 0 z 1 = if z<0 then 0 else 1 := by
  have hc (i : Nat) : ((if i=0 then 1 else 0 : Polynomial ℤ).coeff 0) = if i=0 then 1 else 0 := by
    split_ifs <;> simp
  simp [boxZ,box_apply,coeff_one,hc]

theorem dipole (z : ℤ) :
    boxZ 0 z ((1-Q)^2) = if z=0 then 1 else if z=1 then -1 else 0 := by
  rw [show (1-Q)^2=1-Q*1-Q*1+Q^2*1 by ring,boxZ_add,boxZ_sub,boxZ_sub,
    boxZ_q,boxZ_qpow,boxZ_one,boxZ_one,boxZ_one]
  split_ifs <;> omega

def baseTerm (j : Nat) : Enumerator := (1-T^2)*T^j*(1-Q)^2

theorem base_good (j : Nat) (hj : j%2=0) : Good 2 (baseTerm j) := by
  apply good_isolated _ _ hj (by simp)
  constructor
  · intro z; simp only [dipole]; norm_num1; split_ifs <;> omega
  · intro z hz; simp only [dipole]; norm_num1 at hz; split_ifs <;> omega

def intervalProd (lengths : List Nat) : Enumerator := (lengths.map (interval Q)).prod
def intervalWidth (lengths : List Nat) : Nat := (lengths.map (fun n => n-1)).sum

private theorem interval_prod_good {n : Nat} {p : Enumerator} (hp : Good n p) (ls : List Nat) :
    Good (n+intervalWidth ls) (intervalProd ls * p) := by
  induction ls with
  | nil => simpa [intervalProd,intervalWidth] using hp
  | cons l ls ih =>
    cases l with
    | zero => simp [intervalProd,interval, good_zero]
    | succ h =>
      simpa [intervalProd,intervalWidth, mul_assoc, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        good_interval ih h

/-- A product of arbitrary intervals, including possibly empty intervals, has the
desired signed cutoff profile at its centered width. -/
theorem good_atom (n j h : Nat) (ls : List Nat) (hj : j%2=0)
    (hw : (∀ l ∈ ls, 0<l) → 2+intervalWidth ls+2*h=n) :
    Good n (Q^h * intervalProd ls * baseTerm j) := by
  by_cases hz : 0∈ls
  · have h0 : intervalProd ls=0 := by
      unfold intervalProd
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨0,hz,rfl⟩
    simp [h0,good_zero]
  · have hpos : ∀ l∈ls, 0<l := by
      intro l hl
      cases l with
      | zero => exact (hz hl).elim
      | succ n => omega
    rw [← hw hpos,mul_assoc]
    exact good_qpow (interval_prod_good (base_good j hj) ls) h

end
end WangSorting.SixRunFormal
