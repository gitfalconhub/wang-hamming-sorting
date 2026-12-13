import WangSorting.OddVolume
import WangSorting.Theorem
import Mathlib.Data.Fin.Rev

namespace WangSorting.OddJoinInvolution

open Finset WangEight.Words

private def bitDiff (a b : Fin 2) : ℕ := if a = b then 0 else 1

private theorem bitDiff_le (a b : Fin 2) : bitDiff a b ≤ 1 := by
  unfold bitDiff
  split_ifs <;> omega

private theorem bitDiff_add (a b c : Fin 2) :
    (bitDiff a b + bitDiff b c) % 2 = bitDiff a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem bitDiff_eq_one (a b : Fin 2) : bitDiff a b = 1 ↔ a ≠ b := by
  by_cases h : a = b <;> simp [bitDiff, h]

private theorem switch_left (a b c : Fin 2) (h : a ≠ b) :
    bitDiff a c + bitDiff b c = 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [bitDiff]

private theorem switch_right (a b c : Fin 2) (h : b ≠ c) :
    bitDiff a b + bitDiff a c = 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [bitDiff]

private theorem jump_parity (n : ℕ) (x : Word (n+1)) :
    jumps x % 2 = bitDiff (x 0) (x (Fin.last n)) := by
  induction n with
  | zero =>
    have h : Fin.last 0 = (0 : Fin 1) := by decide
    simp [jumps, bitDiff, h]
  | succ n ih =>
    let z : Word (n+1) := Fin.init x
    let a := x (Fin.last (n+1))
    have hx : WangSorting.Extensions.extend z a = x := by
      exact Fin.snoc_init_self x
    have h := WangSorting.Extensions.jumps_extend z a
    rw [hx] at h
    have first : z 0 = x 0 := rfl
    have step : jumps x = jumps z + bitDiff (z (Fin.last n)) a := by
      simpa [bitDiff, ne_eq, ite_not] using h
    rw [step, Nat.add_mod, ih z, ← first]
    have hd : bitDiff (z (Fin.last n)) a % 2 = bitDiff (z (Fin.last n)) a :=
      Nat.mod_eq_of_lt (by have := bitDiff_le (z (Fin.last n)) a; omega)
    rw [hd]
    exact bitDiff_add _ _ _

private def rev {n : ℕ} (x : Word n) : Word n := fun i => x i.rev

@[simp] private theorem rev_rev {n : ℕ} (x : Word n) : rev (rev x) = x := by
  funext i
  simp [rev]

@[simp] private theorem rev_jumps {n : ℕ} (x : Word n) : jumps (rev x) = jumps x := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold jumps
    apply card_equiv Fin.revPerm
    intro i
    change (i ∈ univ.filter (fun j : Fin n => x j.castSucc.rev ≠ x j.succ.rev)) ↔
      (i.rev ∈ univ.filter (fun j : Fin n => x j.castSucc ≠ x j.succ))
    simp only [mem_filter, mem_univ, true_and, Fin.rev_castSucc, Fin.rev_succ, ne_comm]

@[simp] private theorem rev_weight {n : ℕ} (x : Word n) :
    hammingDist (rev x) (fun _ => 0) = hammingDist x (fun _ => 0) := by
  unfold hammingDist
  apply card_equiv Fin.revPerm
  intro i
  change i ∈ univ.filter (fun j : Fin n => x j.rev ≠ (0 : Fin 2)) ↔
    i.rev ∈ univ.filter (fun j : Fin n => x j ≠ (0 : Fin 2))
  simp

private abbrev Blocks (a b : ℕ) := Word (a+1) × Word (b+1)

/-- Sum of the two within-block linear change counts. -/
def internal {a b : ℕ} (x : Blocks a b) : ℕ := jumps x.1 + jumps x.2

/-- The change across the sole bond between the two nonempty blocks. -/
def seam {a b : ℕ} (x : Blocks a b) : ℕ := bitDiff (x.1 (Fin.last a)) (x.2 0)

private def weight {a b : ℕ} (x : Blocks a b) : ℕ :=
  hammingDist x.1 (fun _ => 0) + hammingDist x.2 (fun _ => 0)

/-- Reverse the unique odd-change block when the total internal count is odd. -/
def reflect {a b : ℕ} (x : Blocks a b) : Blocks a b :=
  if internal x % 2 = 1 then
    if jumps x.1 % 2 = 1 then (rev x.1, x.2) else (x.1, rev x.2)
  else x

@[simp] theorem reflect_internal {a b : ℕ} (x : Blocks a b) :
    internal (reflect x) = internal x := by
  unfold reflect
  split_ifs <;> simp [internal]

@[simp] theorem reflect_weight {a b : ℕ} (x : Blocks a b) :
    weight (reflect x) = weight x := by
  unfold reflect
  split_ifs <;> simp [weight]

theorem reflect_involutive {a b : ℕ} : Function.Involutive (reflect (a := a) (b := b)) := by
  intro x
  by_cases hi : internal x % 2 = 1
  · by_cases h₁ : jumps x.1 % 2 = 1
    · have hr : reflect x = (rev x.1, x.2) := by simp [reflect, hi, h₁]
      have hi' : internal (rev x.1, x.2) % 2 = 1 := by simpa [internal] using hi
      rw [hr]
      simp [reflect, hi', h₁]
    · have hr : reflect x = (x.1, rev x.2) := by simp [reflect, hi, h₁]
      have hi' : internal (x.1, rev x.2) % 2 = 1 := by simpa [internal] using hi
      rw [hr]
      simp [reflect, hi', h₁]
  · simp [reflect, hi]

theorem reflect_seam {a b : ℕ} (x : Blocks a b) (hi : internal x % 2 = 1) :
    seam x + seam (reflect x) = 1 := by
  by_cases h₁ : jumps x.1 % 2 = 1
  · have oddLeft := (bitDiff_eq_one _ _).mp ((jump_parity a x.1).symm.trans h₁)
    have hr : reflect x = (rev x.1, x.2) := by simp [reflect, hi, h₁]
    rw [hr]
    have endRev : (rev x.1) (Fin.last a) = x.1 0 := by simp [rev]
    simpa [seam, endRev] using switch_left (x.1 (Fin.last a)) (x.1 0) (x.2 0) oddLeft.symm
  · have h₂ : jumps x.2 % 2 = 1 := by unfold internal at hi; omega
    have oddRight := (bitDiff_eq_one _ _).mp ((jump_parity b x.2).symm.trans h₂)
    have hr : reflect x = (x.1, rev x.2) := by simp [reflect, hi, h₁]
    rw [hr]
    have startRev : (rev x.2) 0 = x.2 (Fin.last b) := by simp [rev]
    simpa [seam, startRev] using switch_right (x.1 (Fin.last a)) (x.2 0) (x.2 (Fin.last b)) oddRight

/-- At an odd cutoff, toggling the join preserves the bounded-weight count. -/
theorem card_join_eq_toggled (a b k d : ℕ) (hk : k % 2 = 1) :
    (univ.filter (fun x : Blocks a b => internal x + seam x ≤ k ∧ weight x ≤ d)).card =
    (univ.filter (fun x : Blocks a b => internal x + (1 - seam x) ≤ k ∧ weight x ≤ d)).card := by
  apply card_equiv (reflect_involutive (a := a) (b := b)).toPerm
  intro x
  change (x ∈ univ.filter _) ↔ (reflect x ∈ univ.filter _)
  simp only [mem_filter, mem_univ, true_and, reflect_internal, reflect_weight]
  have hs : seam x ≤ 1 := bitDiff_le _ _
  have ht : seam (reflect x) ≤ 1 := bitDiff_le _ _
  by_cases h : internal x = k
  · have hj := reflect_seam x (by rw [h]; exact hk)
    omega
  · omega

/-- Join the two blocks using the original left-to-right coordinate order. -/
def join {a b : ℕ} : Blocks a b ≃ Word ((a+1)+(b+1)) where
  toFun x := Fin.addCases x.1 x.2
  invFun x := (fun i => x (Fin.castAdd _ i), fun i => x (Fin.natAdd _ i))
  left_inv x := by ext i <;> simp
  right_inv x := by
    funext i
    refine Fin.addCases (m := a+1) (n := b+1) ?_ ?_ i <;> intro j <;> simp

private theorem join_left {a b : ℕ} (x : Blocks a b) (i : Fin (a+1)) :
    join x (Fin.castAdd (b+1) i) = x.1 i := by simp [join]

private theorem join_right {a b : ℕ} (x : Blocks a b) (i : Fin (b+1)) :
    join x (Fin.natAdd (a+1) i) = x.2 i := by simp [join]

private theorem join_dist {a b : ℕ} (x y : Blocks a b) :
    hammingDist (join x) (join y) = hammingDist x.1 y.1 + hammingDist x.2 y.2 := by
  simp only [hammingDist, card_filter, Fin.sum_univ_add, join_left, join_right]

private theorem join_jumps {a b : ℕ} (x : Blocks a b) :
    jumps (join x) = internal x + seam x := by
  have ll (i : Fin a) : (Fin.castAdd b i.castSucc).castSucc = Fin.castAdd (b+1) i.castSucc := rfl
  have lr (i : Fin a) : (Fin.castAdd b i.castSucc).succ = Fin.castAdd (b+1) i.succ := rfl
  have sl : (Fin.castAdd b (Fin.last a)).castSucc = Fin.castAdd (b+1) (Fin.last a) := rfl
  have sr : (Fin.castAdd b (Fin.last a)).succ = Fin.natAdd (a+1) (0 : Fin (b+1)) := by
    apply Fin.ext
    simp
  have rl (i : Fin b) : (Fin.natAdd (a+1) i).castSucc = Fin.natAdd (a+1) i.castSucc := rfl
  have rr (i : Fin b) : (Fin.natAdd (a+1) i).succ = Fin.natAdd (a+1) i.succ := by
    apply Fin.ext
    simp
    omega
  simp only [jumps, internal, card_filter]
  let f (i : Fin ((a+1)+b)) : ℕ := if join x i.castSucc ≠ join x i.succ then 1 else 0
  change (∑ i, f i) = _
  rw [Fin.sum_univ_add f, Fin.sum_univ_castSucc]
  dsimp only [f]
  simp only [ll, lr, sl, sr, rl, rr, join_left, join_right]
  have h : ∀ u v : Fin 2, (if u ≠ v then 1 else 0) = bitDiff u v := by
    intro u v
    by_cases h : u = v <;> simp [bitDiff, h]
  rw [h]
  simp [seam, Nat.add_right_comm]

private def flipFirst {a b : ℕ} : Equiv.Perm (Blocks a b) :=
  (mapBits_involutive (n := a+1) (fun _ => true)).toPerm.prodCongr (Equiv.refl _)

private theorem flip_jumps {a b : ℕ} (x : Blocks a b) :
    jumps (join (flipFirst x)) = internal x + (1 - seam x) := by
  rw [join_jumps]
  change jumps (opposite x.1) + jumps x.2 +
    bitDiff (1 - x.1 (Fin.last a)) (x.2 0) = internal x + (1 - seam x)
  have h (u v : Fin 2) : bitDiff (1-u) v = 1 - bitDiff u v := by
    fin_cases u <;> fin_cases v <;> decide
  rw [opposite_jumps, h]
  rfl

private theorem join_zeros (a b : ℕ) :
    join (a := a) (b := b) ((fun _ => 0), (fun _ => 0)) = (fun _ => 0) := by
  funext i
  refine Fin.addCases (m := a+1) (n := b+1) ?_ ?_ i <;> intro j <;> simp [join]

private theorem flip_weight {a b : ℕ} (x : Blocks a b) :
    hammingDist (join (flipFirst x)) (join ((fun _ => 1), (fun _ => 0))) = weight x := by
  rw [join_dist]
  change hammingDist (opposite x.1) (fun _ => 1) + hammingDist x.2 (fun _ => 0) = weight x
  have h : opposite (fun _ : Fin (a+1) => (0 : Fin 2)) = (fun _ => 1) := by
    funext i
    simp [opposite, mapBits]
  rw [← h]
  unfold opposite
  rw [mapBits_dist]
  rfl

/-- Two nonempty grouped blocks have the constant-center volume at every odd
    linear cutoff. The radius is unrestricted. -/
theorem original_volume_eq_ones (a b k d : ℕ) (hk : k % 2 = 1) :
    WangEight.Original.volume ((a+1)+(b+1)) k d
      (join ((fun _ => 1), (fun _ => 0))) =
    WangEight.Original.volume ((a+1)+(b+1)) k d (fun _ => 1) := by
  let zero : Word ((a+1)+(b+1)) := fun _ => 0
  have hc : WangEight.Original.volume ((a+1)+(b+1)) k d zero =
      WangEight.Original.volume ((a+1)+(b+1)) k d (fun _ => 1) := by
    have h : opposite zero = fun _ => 1 := by
      funext i
      simp [opposite, mapBits, zero]
    exact (WangSorting.volume_complement zero).trans (congrArg _ h)
  rw [← hc]
  let vol := fun y : Word ((a+1)+(b+1)) => WangEight.Original.volume ((a+1)+(b+1)) k d y
  have first : vol (join ((fun _ => 1), (fun _ => 0))) =
      (univ.filter (fun x : Blocks a b => internal x + (1 - seam x) ≤ k ∧ weight x ≤ d)).card := by
    unfold vol
    rw [WangSorting.Extensions.volume_sum, ← Equiv.sum_comp (flipFirst.trans (join (a := a) (b := b))), card_filter]
    apply sum_congr rfl
    intro x _
    simp only [Equiv.trans_apply, flip_jumps, flip_weight]
  have second : vol zero =
      (univ.filter (fun x : Blocks a b => internal x + seam x ≤ k ∧ weight x ≤ d)).card := by
    unfold vol
    rw [WangSorting.Extensions.volume_sum, ← Equiv.sum_comp (join (a := a) (b := b)), card_filter]
    apply sum_congr rfl
    intro x _
    have hz : zero = join ((fun _ => 0), (fun _ => 0)) := (join_zeros a b).symm
    rw [join_jumps, hz, join_dist]
    rfl
  change vol _ = vol zero
  rw [first, second]
  exact (card_join_eq_toggled a b k d hk).symm

private theorem prefix_volume_eq_ones (n w k d : ℕ) (hw : w ≤ n) (hk : k % 2 = 1) :
    WangEight.Original.volume n k d (fun i => if i.val < w then 1 else 0) =
    WangEight.Original.volume n k d (fun _ => 1) := by
  cases w with
  | zero =>
    have h : opposite (fun _ : Fin n => (0 : Fin 2)) = (fun _ => 1) := by
      funext i
      simp [opposite, mapBits]
    simpa [h] using WangSorting.volume_complement (n := n) (k := k) (d := d) (fun _ => 0)
  | succ a =>
    by_cases h : a+1 = n
    · congr 1
      funext i
      simp [h, i.isLt]
    · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show a+2 ≤ n by omega)
      have hn : n = (a+1)+(b+1) := by omega
      subst n
      rw [hn]
      have eq : (fun i : Fin ((a+1)+(b+1)) => if i.val < a+1 then (1 : Fin 2) else 0) =
          join ((fun _ => 1), (fun _ => 0)) := by
        funext i
        refine Fin.addCases (m := a+1) (n := b+1) ?_ ?_ i
        · intro j
          rw [join_left]
          exact if_pos j.isLt
        · intro j
          rw [join_right]
          exact if_neg (by simp [Fin.val_natAdd]; omega)
      rw [eq]
      exact original_volume_eq_ones a b k d hk

/-- Wang's sorted center ties the all-ones center at every odd linear cutoff. -/
theorem sorted_volume_eq_ones {n k d : ℕ} (y : Word n) (hk : k % 2 = 1) :
    WangEight.Original.volume n k d (sortedCenter y) =
    WangEight.Original.volume n k d (fun _ => 1) := by
  have hw : WangSorting.weight y ≤ n := by
    unfold WangSorting.weight
    simpa using card_le_univ (s := univ.filter fun i => y i = 1)
  exact prefix_volume_eq_ones n (WangSorting.weight y) k d hw hk

/-- At odd cutoffs the original inequality implies Wang's Remark 4 without
    requiring the original proof's auxiliary statistics for the sorted center. -/
theorem sorted_comparison_of_original {n k d : ℕ} (y : Word n) (hk : k % 2 = 1)
    (h : WangEight.Original.volume n k d y ≤ WangEight.Original.volume n k d (fun _ => 1)) :
    WangEight.Original.volume n k d y ≤ WangEight.Original.volume n k d (sortedCenter y) := by
  rwa [sorted_volume_eq_ones y hk]

#print axioms card_join_eq_toggled
#print axioms original_volume_eq_ones
#print axioms sorted_comparison_of_original

end WangSorting.OddJoinInvolution
