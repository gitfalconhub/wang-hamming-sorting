import WangSorting.SixRunFormalSign
import WangSorting.Theorem

namespace WangSorting.SixRunFormal

open Finset WangEight.Words

/-- Original volume with an integer radius. Negative radii give the empty ball. -/
def signedVolume {n : Nat} (k : Nat) (z : ℤ) (y : Word n) : ℤ :=
  ∑ x : Word n, if jumps x ≤ k ∧ (hammingDist x y:ℤ) ≤ z then 1 else 0

theorem signedVolume_nat {n : Nat} (k d : Nat) (y : Word n) :
    signedVolume k (d:ℤ) y = (WangEight.Original.volume n k d y : ℤ) := by
  rw [← WangEight.Original.volume_eq, volume,card_filter,Nat.cast_sum]
  unfold signedVolume
  apply sum_congr rfl; intro x _
  split_ifs <;> simp_all

theorem signedVolume_neg {n : Nat} (k : Nat) (z : ℤ) (hz : z<0) (y : Word n) :
    signedVolume k z y = 0 := by
  unfold signedVolume
  apply sum_eq_zero; intro x _
  simp [show ¬(hammingDist x y:ℤ)≤z by omega]

theorem signedVolume_reflect {n : Nat} (k : Nat) (z : ℤ) (y : Word n) :
    signedVolume k ((n:ℤ)-1-z) y + signedVolume k z y =
      ∑ x : Word n, if jumps x ≤ k then (1:ℤ) else 0 := by
  unfold signedVolume
  let e : Word n ≃ Word n := (mapBits_involutive (fun _ : Fin n => true)).toPerm
  conv_lhs =>
    lhs
    rw [← e.sum_comp]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  change (if jumps (opposite x) ≤ k ∧ (hammingDist (opposite x) y:ℤ) ≤ (n:ℤ)-1-z then (1:ℤ) else 0) +
    (if jumps x ≤ k ∧ (hammingDist x y:ℤ)≤z then 1 else 0) = _
  rw [opposite_jumps]
  have hd := opposite_dist x y
  split_ifs <;> omega

def signedGap (xs : List Bool) (k : Nat) (z : ℤ) : ℤ :=
  signedVolume k z (asWord (sortedWord xs)) - signedVolume k z (asWord xs)

/-- At cutoff two the original sorting theorem and antipodal pairing control
both halves of the signed radius profile, including radii outside the cube. -/
theorem signedGap_mirror_two (xs : List Bool) :
    MirrorSign ((xs.length:ℤ)-1) (signedGap xs 2) := by
  have hn : (sortedWord xs).length = xs.length := by
    rw [word_length_counts (sortedWord xs), count_sorted_false,count_sorted_true,← word_length_counts]
  constructor
  · intro z
    have a := signedVolume_reflect 2 z (asWord (sortedWord xs))
    have b := signedVolume_reflect 2 z (asWord xs)
    have hr := congrArg (fun j : Nat => (j:ℤ)-1-z) hn
    have ht := congrArg (fun j : Nat => ∑ x : Word j, if jumps x ≤ 2 then (1:ℤ) else 0) hn
    rw [hr,ht] at a
    unfold signedGap; omega
  · intro z hz
    by_cases hz0 : z < 0
    · simp [signedGap,signedVolume_neg _ _ hz0]
    obtain ⟨d,rfl⟩ : ∃ d : Nat, z=(d:ℤ) := ⟨z.toNat,by omega⟩
    rw [signedGap,signedVolume_nat,signedVolume_nat,sub_nonneg]
    exact_mod_cast sorted_volume_two_list xs d (by omega)

end WangSorting.SixRunFormal
