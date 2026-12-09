import WangSorting.OddReduction

namespace WangSorting.Extensions
open Finset WangEight.Words WangSorting.OddReduction

def extend {n} (x : Word n) (a : Fin 2) : Word (n+1) := Fin.snoc x a

@[simp] theorem extend_last {n} (x : Word n) (a : Fin 2) : extend x a (Fin.last n) = a := by simp [extend]

@[simp] theorem extend_cast {n} (x : Word n) (a : Fin 2) (i : Fin n) :
    extend x a i.castSucc = x i := by simp [extend]

theorem jumps_extend {n} (x : Word (n+1)) (a : Fin 2) :
    jumps (extend x a) = jumps x + (if x (Fin.last n) ≠ a then 1 else 0) := by
  simp only [jumps,card_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.succ_last, extend_last, extend_cast]

theorem dist_extend {n} (x y : Word n) (a b : Fin 2) :
    hammingDist (extend x a) (extend y b) = hammingDist x y + (if a ≠ b then 1 else 0) := by
  simp only [hammingDist,card_filter]
  rw [Fin.sum_univ_castSucc]
  simp

private theorem sum_extend {n} (f : Word (n+1) → Nat) :
    ∑ x, f x = ∑ z : Word n, ∑ a : Fin 2, f (extend z a) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => Fin 2)) f, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem volume_sum {n k d} (y : Word n) : WangEight.Original.volume n k d y =
    ∑ x : Word n, if jumps x ≤ k ∧ hammingDist x y ≤ d then 1 else 0 := by
  simp only [WangEight.Original.volume,card_filter,WangEight.Original.jumps_eq]

private theorem two_extensions {n k d} (y : Word (n+1)) (c : Fin 2) :
    WangEight.Original.volume _ k d (extend (extend y 0) c) =
      ∑ z : Word (n+1), extensions (z (Fin.last n)) c (jumps z) (hammingDist z y) k d := by
  rw [volume_sum, sum_extend, sum_extend]
  apply sum_congr rfl
  intro z _
  simp only [extensions,hit,delta,jumps_extend,dist_extend,extend_last]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  split_ifs <;> rfl

/-- Eliminate the final two coordinates at every cutoff at least three. The
    statement uses the original linear count and has no sub-half-radius hypothesis. -/
theorem two_bit_recurrence {n} (y : Word (n+1)) (K d : Nat) :
    WangEight.Original.volume _ (K+3) (d+1) (extend (extend y 0) 1) +
      WangEight.Original.volume _ (K+1) d y + WangEight.Original.volume _ K d y =
    WangEight.Original.volume _ (K+2) (d+1) (extend (extend y 0) 0) +
      WangEight.Original.volume _ (K+3) d y + WangEight.Original.volume _ (K+2) d y := by
  rw [two_extensions,two_extensions]
  simp only [volume_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  exact extension_identity _ _ _ _ _

end WangSorting.Extensions
