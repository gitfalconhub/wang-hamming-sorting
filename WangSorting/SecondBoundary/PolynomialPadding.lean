import WangSorting.SecondBoundary.ShellCorrections
import WangSorting.OddVolume

namespace WangSorting.SecondBoundary.PolynomialPadding

open Finset WangEight.Words WangSorting.Extensions _root_.WangSorting.SecondBoundary.ShellCorrections

/-- Extending a zero tail by one site has the same polynomial contribution as
allocating that site a zero or a one in the candidate prefix. -/
theorem poly_step (r : ℕ) (first last : Fin 2) (M q : ℤ)
    (parity : (r + first.val) % 2 = last.val) :
    poly r first (M + 1) q =
      poly (r + if last ≠ 0 then 1 else 0) first M q +
      poly (r + if last ≠ 1 then 1 else 0) first M (q - 1) := by
  match r with
  | 0 | 1 | 2 | 3 =>
    fin_cases first <;> fin_cases last <;> norm_num [poly] at * <;> ring_nf
  | r+4 =>
    fin_cases last <;> simp [poly]

private theorem sum_extensions {n} (f : Word (n + 1) → ℤ) :
    ∑ x, f x = ∑ p : Word n, ∑ u : Fin 2, f (extend p u) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => Fin 2)) f,
    Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private theorem extend_first {a} (p : Word (a+1)) (u : Fin 2) :
    extend p u 0 = p 0 := extend_cast p u 0

/-- Moving a zero from the exterior into the center prefix leaves the unrestricted
shell polynomial unchanged. The parameter b encodes a remaining exterior of b+1. -/
theorem polynomialSum_zero {a} (B : Word (a+1)) (b h : ℕ) :
    polynomialSum (extend B 0) b h = polynomialSum B (b+1) h := by
  unfold polynomialSum
  rw [sum_extensions]
  apply sum_congr rfl
  intro p _
  rw [Fin.sum_univ_two]
  simp only [jumps_extend, extend_first, weightAt, dist_extend, ne_eq, not_true_eq_false,
    if_false, Nat.add_zero, Nat.cast_add, Nat.cast_one]
  have hp := DirectedTail.signed_tail p
  have parity : (jumps p + (p 0).val) % 2 = (p (Fin.last a)).val := by omega
  have step := (poly_step (jumps p) (p 0) (p (Fin.last a)) ((b+1:ℕ):ℤ)
    ((h:ℤ)-(hammingDist p B:ℤ)) parity).symm
  push_cast at step
  convert step using 2
  norm_num
  ring_nf

/-- Append the specified number of zeros to an already nonempty word. -/
def appendZeros {a} (B : Word (a+1)) : (z : ℕ) → Word (a+z+1)
  | 0 => B
  | z+1 => extend (appendZeros B z) 0

theorem polynomialSum_zeros {a} (B : Word (a+1)) (z b h : ℕ) :
    polynomialSum (appendZeros B z) b h = polynomialSum B (b+z) h := by
  induction z generalizing b with
  | zero => rfl
  | succ z ih =>
    rw [appendZeros, polynomialSum_zero, ih]
    congr 1
    omega

theorem appendZeros_get {a} (B : Word (a+1)) (z : ℕ) (i : Fin (a+z+1)) :
    appendZeros B z i = if hi : i.val < a+1 then B ⟨i.val,hi⟩ else 0 := by
  induction z with
  | zero => simp [appendZeros, i.isLt]
  | succ z ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [appendZeros]
    · simpa only [appendZeros, extend_cast, Fin.val_castSucc] using ih j

/-- The canonical block with w+1 initial ones and z zeros gives the same
polynomial as the all-one prefix with z additional exterior zeros. -/
theorem grouped_polynomialSum (w z b h : ℕ) :
    polynomialSum (fun i : Fin (w+z+1) => if i.val < w+1 then 1 else 0) b h =
      polynomialSum (fun _ : Fin (w+1) => 1) (b+z) h := by
  have block : appendZeros (fun _ : Fin (w+1) => (1 : Fin 2)) z =
      (fun i => if i.val < w+1 then 1 else 0) := by
    funext i
    rw [appendZeros_get]
    split <;> rfl
  rw [← block, polynomialSum_zeros]

end WangSorting.SecondBoundary.PolynomialPadding
