import ArcRanks
import TransitionCosts
namespace WangSorting.NegativePairs
open Finset WangSorting.CrossingCount WangSorting.ArcRanks WangSorting.LowerTelescope
open WangSorting.TransitionCosts
open WangSorting.PairChord (bin4)
open WangSorting.ShiftedSites (missing4)
set_option maxHeartbeats 2400000

theorem bin_sum (c v : ℤ) :
    bin4 (v-c+1) = hit (c-1) v + 4*hit c v + 6*hit (c+1) v + 4*hit (c+2) v + hit (c+3) v := by
  unfold bin4 hit
  split_ifs <;> omega

theorem expandD (m Q c v : ℤ) (e : m = Q+2*c+1) :
    D m c v = 16-loss Q (c-1) v-4*loss Q c v-6*loss Q (c+1) v-4*loss Q (c+2) v-loss Q (c+3) v := by
  unfold D missing4 loss
  rw [show 1-m-(v-c)+1 = -Q-v-c+1 by omega, bin_sum c v, bin_sum c (-Q-v)]
  ring

def triangles (a : ℕ) (F : ℕ → ℕ → ℤ) (g : ℤ → ℤ) :=
  ∑ j ∈ range a, ∑ i ∈ range j, g (F i j)

theorem expand_cost (m Q c : ℤ) (e : m = Q+2*c+1) (a : ℕ) (F : ℕ → ℕ → ℤ) :
    triangles a F (D m c) = triangles a F (fun _ => 16)
    - triangles a F (loss Q (c-1)) - 4*triangles a F (loss Q c)
    - 6*triangles a F (loss Q (c+1)) - 4*triangles a F (loss Q (c+2))
    - triangles a F (loss Q (c+3)) := by
  unfold triangles
  simp_rw [expandD m Q c _ e, sum_sub_distrib, mul_sum]

/-- Negative terminal height version of (3), including the h = 0 correction. -/
theorem negative_pairs (H : ℕ → ℤ) (n : ℕ) (step : path H n)
    (m Q c q : ℤ) (e : m = Q+2*c+1) (hc : 1 ≤ c) (hq : q = H n-H 0)
    (lo : -Q ≤ q) (hi : q < 0) (Y : ℕ → ℤ)
    (arr : ∀ i : Fin (downs H n).card, Y i.val = H (idx (downs H n) i+1)-H 0) :
    rankCost m c q (downs H n).card ≤ pairCost m c q Y (downs H n).card := by
  let a := (downs H n).card
  let A := fun i j : ℕ => q+Y i-Y j
  let B := fun (i : ℕ) (_ : ℕ) => q+(i:ℤ)+1
  have s : ∀ h, 0 ≤ h → triangles a A (loss Q h) ≤ triangles a B (loss Q h) :=
    fun h hh => single_threshold H n step Q q h hq lo hi hh Y arr
  have v : triangles a A (fun _ => 16) = triangles a B (fun _ => 16) := rfl
  change triangles a B (D m c) ≤ triangles a A (D m c)
  rw [expand_cost m Q c e, expand_cost m Q c e]
  linarith only [v,s (c-1) (by omega),s c (by omega),s (c+1) (by omega),
    s (c+2) (by omega),s (c+3) (by omega)]

theorem negative_column (H : ℕ → ℤ) (n : ℕ) (step : path H n)
    (m Q c q : ℤ) (e : m = Q+2*c+1) (hc : 2 ≤ c) (hq : q = H n-H 0)
    (lo : -Q ≤ q) (hi : q < 0) (Y : ℕ → ℤ)
    (arr : ∀ i : Fin (downs H n).card, Y i.val = H (idx (downs H n) i+1)-H 0)
    (X : ℤ → ℤ) (s : ∀ r, q ≤ r → X (r+1)-X r = rate m c r + L m c r) :
    fromNegative m c q Y (downs H n).card X ≤ X (ups H n).card := by
  have h : ((ups H n).card:ℤ) = q+(downs H n).card := by
    have := drift_count H n step
    omega
  rw [h]
  refine lower_column m c q _ hc (by omega) (by omega) X Y ?_
    (negative_pairs H n step m Q c q e (by omega) hq lo hi Y arr)
  intro r hr
  rw [s r hr]
  unfold rate slope
  rw [reverse_empty m c r (by omega),reverse_empty m c (r+1) (by omega)]

theorem one_negative (H : ℕ → ℤ) (n : ℕ) (step : path H n)
    (m Q q : ℤ) (e : m = Q+3) (hq : q = H n-H 0)
    (lo : 1-Q ≤ q) (hi : q < 0) (Y : ℕ → ℤ)
    (arr : ∀ i : Fin (downs H n).card, Y i.val = H (idx (downs H n) i+1)-H 0)
    (X : ℤ → ℤ) (s : ∀ r, q ≤ r → X (r+1)-X r = rate m 1 r + L m 1 r) :
    fromNegative m 1 q Y (downs H n).card X ≤ X (ups H n).card := by
  have a := negative_pairs H n step m Q 1 q (by omega) le_rfl hq (by omega) hi Y arr
  have r : ∀ b : ℕ, X q + ∑ i ∈ range b, (12+L m 1 (q+(i:ℤ))) ≤ X (q+(b:ℤ)) := by
    intro b
    induction b with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, Nat.cast_succ, ← add_assoc q (j:ℤ) 1]
      have g := s (q+j) (by omega)
      have t : 12 ≤ rate m 1 (q+j) := by
        rw [rate_one m _ (by omega) (by omega)]
        split_ifs <;> omega
      linarith only [g,t,ih]
  have bound : (∑ i ∈ range (downs H n).card,
      (N m 1 (Y i)+N m 1 q+N m 1 (q-Y i)+L m 1 q)) ≤
      ∑ _i ∈ range (downs H n).card, (12+L m 1 q) := by
    apply sum_le_sum
    intro i _
    linarith only [cap m 1 (Y i), cap m 1 q, cap m 1 (q-Y i)]
  rw [sum_const, card_range, nsmul_eq_mul] at bound
  have h := r (downs H n).card
  rw [← weighted_sum, show q+((downs H n).card:ℤ) = (ups H n).card by
    have := drift_count H n step; omega] at h
  unfold fromNegative
  linarith only [bound,h,a]

end WangSorting.NegativePairs
