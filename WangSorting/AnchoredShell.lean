import WangSorting.OddVolume

namespace WangSorting.Extensions

open Finset WangEight.Words

/-- Candidates on the exact Hamming shell and exact linear-jump level whose
    final bit differs from the indicated bit. -/
def anchoredShell {n : Nat} (y : Word (n+1)) (c : Fin 2) (k d : Nat) : Nat :=
  (univ.filter (fun x : Word (n+1) => WangEight.Original.jumps x = k ∧
    hammingDist x y = d ∧ x (Fin.last n) ≠ c)).card

/-- Appending one center bit splits the volume into two prefix volumes, with
    the exact anchored shell correcting their overlap at the two cutoffs. -/
theorem one_bit_anchored_shell {n : Nat} (y : Word (n+1)) (c : Fin 2) (k d : Nat) :
    WangEight.Original.volume _ (k+1) (d+1) (extend y c) + anchoredShell y c (k+1) (d+1) =
      WangEight.Original.volume _ (k+1) (d+1) y + WangEight.Original.volume _ k d y := by
  rw [volume_sum, sum_extend]
  simp only [anchoredShell, card_filter, ← WangEight.Original.jumps_eq, volume_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [Fin.sum_univ_two, jumps_extend, dist_extend]
  generalize x (Fin.last n) = a
  fin_cases c <;> fin_cases a <;> norm_num
  all_goals split_ifs <;> omega

end WangSorting.Extensions
