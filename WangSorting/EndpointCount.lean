import WangSorting.OddVolume

namespace WangSorting.Extensions

open Finset WangEight.Words

/-- Neighbors of `y00` within radius `d+1` that meet the original linear jump
    cutoff and have equal final bits. -/
def equalEndingVolume {n : Nat} (y : Word n) (k d : Nat) : Nat :=
  (univ.filter (fun x : Word (n+1+1) =>
    WangEight.Original.jumps x ≤ k ∧ hammingDist x (extend (extend y 0) 0) ≤ d+1 ∧
    x (Fin.last n).castSucc = x (Fin.last (n+1)))).card

private theorem sum_extend_two {n : Nat} (f : Word (n+1+1) → Nat) :
    ∑ x, f x = ∑ z : Word n, ∑ a : Fin 2, ∑ b : Fin 2, f (extend (extend z a) b) := by
  rw [sum_extend, sum_extend]

/-- The two unequal endings each cost one mismatch. One adds one jump, and
    the other adds two, determined by the final bit of the prefix. -/
theorem equal_ending_recurrence {n : Nat} (y : Word n) (K d : Nat) :
    equalEndingVolume y (K+2) d + WangEight.Original.volume _ (K+1) d y +
      WangEight.Original.volume _ K d y =
    WangEight.Original.volume _ (K+2) (d+1) (extend (extend y 0) 0) := by
  simp only [equalEndingVolume, card_filter, ← WangEight.Original.jumps_eq, volume_sum]
  conv_lhs => lhs; lhs; rw [sum_extend_two]
  rw [sum_extend_two (n:=n) (f:=fun x => if jumps x ≤ K+2 ∧
    hammingDist x (extend (extend y 0) 0) ≤ d+1 then 1 else 0)]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  cases n with
  | zero =>
    have h1 (a : Fin 2) : jumps (extend z a) = 0 := by simp [jumps]
    have hj : jumps z = 0 := rfl
    have hd : hammingDist z y = 0 := by simp [hammingDist]
    simp only [Fin.sum_univ_two, jumps_extend, dist_extend, extend_last, extend_cast, h1, hj, hd]
    norm_num
    omega
  | succ n =>
    simp only [Fin.sum_univ_two, jumps_extend, dist_extend, extend_last, extend_cast]
    generalize z (Fin.last n) = t
    fin_cases t <;> norm_num <;> omega

/-- Adding `01` to a nonempty center and increasing its radius by one adds
    exactly the shorter prefix volume at cutoff `K+2` and its equal-ending count. -/
theorem two_bit_equal_ending {n : Nat} (y : Word (n+1)) (K d : Nat) :
    WangEight.Original.volume _ (K+3) (d+1) (extend (extend y 0) 1) =
      WangEight.Original.volume _ (K+3) d y + WangEight.Original.volume _ (K+2) d y +
      equalEndingVolume y (K+2) d := by
  have he := equal_ending_recurrence y K d
  have hv := two_bit_recurrence y K d
  omega

end WangSorting.Extensions
