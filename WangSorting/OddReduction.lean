import WangEight.Original

namespace WangSorting.OddReduction

open Finset WangEight.Words

/-- Indicator that a candidate meets both cutoffs. -/
def hit (k d j r : Nat) : Nat := if j ≤ k ∧ r ≤ d then 1 else 0

/-- One mismatched coordinate or one changing edge. -/
def delta (a b : Fin 2) : Nat := if a ≠ b then 1 else 0

/-- Sum the four possibilities for bits appended to a candidate ending in `t`.
    The center has appended bits `0,c`. -/
def extensions (t c : Fin 2) (j r k d : Nat) : Nat :=
  ∑ a : Fin 2, ∑ b : Fin 2, hit k d (j + delta t a + delta a b) (r + delta a 0 + delta b c)

/-- Exact local elimination of the last two coordinates, with cutoff `K+3`.
    It holds without a parity hypothesis and without the sub-half radius restriction. -/
theorem extension_identity (t : Fin 2) (j r K d : Nat) :
    extensions t 1 j r (K+3) (d+1) + hit (K+1) d j r + hit K d j r =
    extensions t 0 j r (K+2) (d+1) + hit (K+3) d j r + hit (K+2) d j r := by
  simp only [extensions,Fin.sum_univ_two]
  fin_cases t <;> norm_num [delta,hit]
  all_goals omega

end WangSorting.OddReduction
