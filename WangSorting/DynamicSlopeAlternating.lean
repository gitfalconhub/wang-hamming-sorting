import WangSorting.DynamicSlopeCompression

namespace WangSorting.DynamicSlope

open Polynomial Finset WangEight.Words LongRun TraceBridge RunDifferences

noncomputable section
private abbrev t : Enumerator := C (X : Polynomial ℤ)
private abbrev q : Enumerator := X

/-- Number of i-jump-budget candidates before imposing the Hamming constraint. -/
private def total (n i : Nat) : Nat := ∑ x : Word n, if jumps x ≤ i then 1 else 0

private theorem zero_step (n : Nat) : total (n+2) 0=total (n+1) 0 := by
  unfold total
  rw [Extensions.sum_extend]
  apply sum_congr rfl
  intro x _
  simp only [Fin.sum_univ_two, Extensions.jumps_extend]
  generalize x (Fin.last n)=c
  fin_cases c <;> norm_num

private theorem one_step (n : Nat) : total (n+2) 1=total (n+1) 1 + total (n+1) 0 := by
  unfold total
  rw [Extensions.sum_extend,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [Fin.sum_univ_two, Extensions.jumps_extend]
  generalize x (Fin.last n)=c
  fin_cases c <;> norm_num [add_comm]

private theorem zero_total (n : Nat) : total (n+1) 0=2 := by
  induction n with
  | zero => decide +kernel
  | succ n ih => exact (zero_step n).trans ih

private theorem one_total (n : Nat) : total (n+1) 1=2*(n+1) := by
  induction n with
  | zero => decide +kernel
  | succ n ih => rw [one_step,ih,zero_total]; omega

theorem one_midpoint (xs : List Bool) (d : Nat) (h : xs.length=2*d+1) :
    value xs 1 d = 2*d+1 := by
  have count := Flips.odd_midpoint_double_volume h 1 (asWord xs)
  have hc : (univ.filter (fun x : Word xs.length => WangEight.Original.jumps x ≤ 1)).card =
      total xs.length 1 := by simp only [total,card_filter,WangEight.Original.jumps_eq]
  rw [hc] at count
  have ht : total xs.length 1 = 2*(2*d+1) := by rw [h,one_total]
  rw [ht] at count
  unfold value
  omega

private def Z (b : Bool) (s : Nat) := zig b (2*s+1)

private theorem pair_product (b : Bool) (s : Nat) : mats (Z b s) =
    (transfer b t q * transfer (!b) t q)^s * transfer b t q := by
  induction s with
  | zero => simp [Z,zig,mats]
  | succ s ih =>
    have hx : Z b (s+1)= b::(!b)::Z b s := by
      unfold Z
      rw [show 2*(s+1)+1=(2*s+1)+1+1 by omega]
      simp only [zig,Bool.not_not]
    rw [hx]
    change transfer b t q * (transfer (!b) t q * mats (Z b s)) = _
    rw [ih,pow_succ']
    simp only [mul_assoc]

private theorem pair_matrix (b : Bool) :
    let A := transfer b t q * transfer (!b) t q
    A^2 = (2*q + t^2*(1+q^2)) • A -
      (q^2*(1-t^2)^2) • (1 : Matrix (Fin 2) (Fin 2) Enumerator) := by
  dsimp only
  apply Matrix.ext
  intro i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [transfer,Matrix.mul_apply,Fin.sum_univ_two,pow_two] <;> ring

private theorem pair_poly (b : Bool) (s : Nat) :
    let P := fun j => ordinary (Z b j)
    P (s+2) + q^2*P s =
      q*P (s+1)+q*P (s+1) + t^2*P (s+1)+q^2*(t^2*P (s+1)) +
      q^2*(t^2*P s)+q^2*(t^2*P s) - q^2*(t^2*(t^2*P s)) := by
  let A := transfer b t q * transfer (!b) t q
  let M := fun j => mats (Z b j)
  let entries := fun (H : Matrix (Fin 2) (Fin 2) Enumerator) => ∑ i, ∑ j, H i j
  have ev (j : Nat) : entries (M j)=(1+t)*ordinary (Z b j) :=
    ordinary_product _ (by simp [Z])
  have powrel : M (s+2) = (2*q + t^2*(1+q^2)) • M (s+1) -
        (q^2*(1-t^2)^2) • M s := by
    simp only [M,pair_product]
    rw [pow_add, pair_matrix, mul_sub, Matrix.mul_smul,Matrix.mul_smul,mul_one,pow_succ,
      sub_mul,Matrix.smul_mul,Matrix.smul_mul]
    simp only [pow_succ]
  have rel := congrArg entries powrel
  have sube (X Y : Matrix (Fin 2) (Fin 2) Enumerator) : entries (X-Y)=entries X-entries Y := by
    simp [entries]; abel
  have smule (u : Enumerator) (X : Matrix (Fin 2) (Fin 2) Enumerator) :
      entries (u • X)=u*entries X := by simp [entries]; ring
  rw [sube,smule,smule,ev,ev,ev] at rel
  dsimp only
  have ne : (1+t : Enumerator) ≠ 0 := by
    intro h
    have hh := congrArg (fun z : Enumerator => (z.coeff 0).coeff 0) h
    norm_num [t] at hh
  apply mul_left_cancel₀ ne
  linear_combination rel

private theorem box_one_t2 (d : Nat) (p : Enumerator) : box 1 d (t^2*p)=0 := by
  rw [box_apply]
  apply sum_eq_zero
  intro r _
  apply sum_eq_zero
  intro j hj
  have hj' := mem_range.mp hj
  simp [t,←map_pow, coeff_X_pow_mul',show ¬2≤j by omega]

/-- Successive second differences of the sparse cutoff-three alternating volume. -/
theorem alternating_second (b : Bool) (r : Nat) :
    value (zig b (2*(r+3)+1)) 3 (r+2) + value (zig b (2*(r+1)+1)) 3 r =
    2*value (zig b (2*(r+2)+1)) 3 (r+1) + (2*r+5) := by
  have rel := congrArg (box 3 (r+2)) (pair_poly b (r+1))
  have qs (d : Nat) (p : Enumerator) : box 3 (d+2) (q^2*p)=box 3 d p := by
    rw [pow_two,mul_assoc,LongRun.box_shift_q,LongRun.box_shift_q]
  simp only [map_add,map_sub,qs,LongRun.box_shift_q,LongRun.box_shift_t,
    box_one_t2,ordinary_box] at rel
  have mid := one_midpoint (Z b (r+2)) (r+2) (by simp [Z])
  have early (j : Nat) (hj : r+1≤j) : value (Z b j) 1 r=0 := by
    unfold value
    apply Int.ofNat_eq_zero.mpr
    apply Flips.volume_zero_of_many_changes
    have h := jumps_zig b (2*j)
    change WangEight.Original.jumps (asWord (zig b (2*j+1))) = 2*j at h
    change 1+2*r < WangEight.Original.jumps (asWord (zig b (2*j+1)))
    omega
  change value (Z b (r+3)) 3 (r+2) + value (Z b (r+1)) 3 r =
      2*value (Z b (r+2)) 3 (r+1) + (2*r+5)
  have e1 := early (r+1) (by omega)
  have e2 := early (r+2) (by omega)
  change value (Z b (r+3)) 3 (r+2) + value (Z b (r+1)) 3 r =
      value (Z b (r+2)) 3 (r+1) + value (Z b (r+2)) 3 (r+1) +
      value (Z b (r+2)) 1 (r+2) + value (Z b (r+2)) 1 r +
      value (Z b (r+1)) 1 r + value (Z b (r+1)) 1 r - 0 at rel
  rw [mid,e2,e1] at rel
  omega

/-- The cutoff-three candidate count of the shortest center with 2s changes
at its first feasible radius is exactly the sum of the first s squares. -/
theorem alternating_squares (b : Bool) (r : Nat) :
    value (zig b (2*(r+1)+1)) 3 r = ∑ i ∈ range (r+1), ((i:ℤ)+1)^2 := by
  let F := fun r => value (zig b (2*(r+1)+1)) 3 r
  let S := fun r => ∑ i ∈ range (r+1), ((i:ℤ)+1)^2
  have steps (r : Nat) : F r = S r ∧ F (r+1) = S (r+1) := by
    induction r with
    | zero => cases b <;> decide +kernel
    | succ r ih =>
      refine ⟨ih.2,?_⟩
      have sec := alternating_second b r
      change F (r+2) + F r = 2 * F (r+1) + (2*r+5) at sec
      rw [ih.1,ih.2] at sec
      change F (r+2)=S (r+2)
      have s1 : S (r+1)=S r+((r:ℤ)+2)^2 := by
        simp only [S,sum_range_succ _ (r+1),Nat.cast_add,Nat.cast_one]; ring
      have s2 : S (r+2)=S (r+1)+((r:ℤ)+3)^2 := by
        simp only [S,sum_range_succ _ (r+2),Nat.cast_add,Nat.cast_ofNat]; ring
      rw [s1] at sec
      rw [s2,s1]
      linarith
  exact (steps r).1

end
end WangSorting.DynamicSlope
