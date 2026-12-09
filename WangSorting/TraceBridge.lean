import WangSorting.RunDifferences
import WangSorting.WordBridge
import WangSorting.OddVolume
import WangSorting.FourFlips
import WangEight.Normalization
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.Coeff

namespace WangSorting.TraceBridge

open Finset WangEight.Words WangSorting.Extensions WangSorting.Flips WangSorting.RunDifferences

variable {R : Type*} [CommRing R]

/-- Matrix for each bit, multiplied from left to right in the word's given order. -/
def product {n : Nat} (t q : R) (y : Word n) : Matrix (Fin 2) (Fin 2) R :=
  (List.ofFn (fun i => transfer (decide (y i = 1)) t q)).prod

private def mismatch (a b : Fin 2) : Nat := if a ≠ b then 1 else 0

private theorem entry (t q : R) (a b c : Fin 2) :
    transfer (decide (c=1)) t q a b = t^(mismatch a b) * q^(mismatch b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [mismatch,transfer]

private theorem appended_product {n : Nat} (t q : R) (y : Word n) (c : Fin 2) :
    product t q (extend y c) = product t q y * transfer (decide (c=1)) t q := by
  rw [product,List.ofFn_succ_last]
  simp [product]

private theorem sum_words {n} (f : Word (n+1) → R) :
    ∑ x, f x = ∑ z : Word n, ∑ a : Fin 2, f (extend z a) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => Fin 2)) f,
    Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private def pathWeight {n : Nat} (t q : R) (y : Word (n+1)) (a : Fin 2) (x : Word (n+1)) : R :=
  t^(jumps x + mismatch a (x 0)) * q^(hammingDist x y)

private theorem weight_snoc {n : Nat} (t q : R) (y x : Word (n+1)) (a b c : Fin 2) :
    pathWeight t q (extend y c) a (extend x b) =
    pathWeight t q y a x * transfer (decide (c=1)) t q (x (Fin.last n)) b := by
  have hz : (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc := rfl
  simp only [pathWeight,jumps_extend,hz,extend_cast,dist_extend,entry,mismatch,pow_add]
  ring

private theorem path_product {n} (t q : R) (y : Word (n+1)) (a : Fin 2) (f : Fin 2 → R) :
    (∑ x : Word (n+1), pathWeight t q y a x * f (x (Fin.last n))) =
    ∑ b : Fin 2, product t q y a b * f b := by
  induction n generalizing f with
  | zero =>
    rw [sum_words]
    simp only [Fintype.sum_unique]
    apply sum_congr rfl
    intro b _
    have ez (v : Word 0) (c : Fin 2) : extend v c 0 = c := extend_last v c
    have hy : y = extend (fun i : Fin 0 => i.elim0) (y 0) := by
      funext i; fin_cases i; exact (ez _ _).symm
    have single (v : Word 1) : product t q v = transfer (decide (v 0=1)) t q := by
      simp [product,List.ofFn_succ]
    rw [single,entry,hy]
    have dist0 (v w : Word 0) : hammingDist v w=0 := by simp [hammingDist]
    by_cases ha : a=b <;> by_cases hb : b=y 0 <;>
      simp [pathWeight,jumps,ez,dist_extend,dist0,mismatch,ha,hb]
  | succ n ih =>
    let z : Word (n+1) := fun i => y i.castSucc
    let c := y (Fin.last (n+1))
    have hy : y=extend z c := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [z,c]
    rw [hy,sum_words,appended_product]
    simp only [weight_snoc,extend_last,mul_assoc,← mul_sum]
    rw [ih z (fun u => ∑ i : Fin 2, transfer (decide (c=1)) t q u i * f i)]
    simp only [mul_sum,Matrix.mul_apply,sum_mul,mul_assoc]
    rw [Finset.sum_comm]

/-- The cyclic trace enumerates each candidate once, weighted by its cyclic changes and
its Hamming distance from the actual center. The coefficient ring is arbitrary. -/
theorem trace_generating {n} (t q : R) (y : Word (n+1)) :
    Matrix.trace (product t q y) =
    ∑ x : Word (n+1), t^(marks x).card * q^(hammingDist x y) := by
  let M := product t q y
  have each (a : Fin 2) : M a a =
      ∑ x : Word (n+1), pathWeight t q y a x * (if x (Fin.last n)=a then 1 else 0) := by
    have h := path_product t q y a (fun b => if b=a then 1 else 0)
    simpa [M] using h.symm
  change (∑ a : Fin 2, M a a) = _
  simp_rw [each]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  have hm : (marks x).card = jumps x + mismatch (x (Fin.last n)) (x 0) := by
    unfold mismatch
    rw [← WangEight.Normalization.circular_eq_jumps]
    simp [marks,card_filter,WangEight.Normalization.circular]
  rw [hm]
  simp [pathWeight]

/-- Summing all four matrix entries allows both states before the first bit.
    One agrees with the first candidate bit and one introduces a single jump. -/
theorem entry_sum_generating {n : Nat} (t q : R) (y : Word (n+1)) :
    (∑ a : Fin 2, ∑ b : Fin 2, product t q y a b) =
    (1+t) * ∑ x : Word (n+1), t^(jumps x) * q^(hammingDist x y) := by
  have row (a : Fin 2) :
      (∑ b : Fin 2, product t q y a b) = ∑ x : Word (n+1), pathWeight t q y a x := by
    simpa using (path_product t q y a (fun _ => 1)).symm
  simp_rw [row]
  rw [Finset.sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [Fin.sum_univ_two]
  generalize hx : x 0 = bit
  simp only [pathWeight, hx]
  fin_cases bit <;> simp [mismatch,pow_add] <;> ring

open Polynomial

/-- The outer indeterminate records Hamming distance, the inner indeterminate cyclic changes. -/
abbrev Enumerator := Polynomial (Polynomial ℤ)

noncomputable def polynomial {n : Nat} (y : Word n) : Enumerator :=
  Matrix.trace (product (C (X : Polynomial ℤ)) (X : Enumerator) y)

/-- An additive functional summing all coefficients in the cutoff/radius rectangle. -/
noncomputable def box (k d : Nat) : Enumerator →+ ℤ :=
  ∑ r ∈ range (d+1), ∑ j ∈ range (k+1),
    ((lcoeff ℤ j).toAddMonoidHom.comp (lcoeff (Polynomial ℤ) r).toAddMonoidHom)

theorem box_apply (k d : Nat) (p : Enumerator) :
    box k d p = ∑ r ∈ range (d+1), ∑ j ∈ range (k+1), (p.coeff r).coeff j := by
  simp [box]

/-- A residual divisible by the `s`th power of the mismatch variable is invisible
inside the radius-`d` coefficient sum whenever `d < s`. -/
theorem box_X_pow_mul_zero (k d s : Nat) (h : d < s) (p : Enumerator) :
    box k d (X^s * p) = 0 := by
  rw [box_apply]
  apply sum_eq_zero
  intro r hr
  have hr' := mem_range.mp hr
  simp [coeff_X_pow_mul', show ¬s≤r by omega]

theorem box_term (k d changes dist : Nat) :
    box k d ((C (X : Polynomial ℤ) : Enumerator)^changes * X^dist) =
      if changes ≤ k ∧ dist ≤ d then 1 else 0 := by
  rw [box_apply, ← map_pow, C_mul_X_pow_eq_monomial]
  have inner (r : Nat) : (∑ j ∈ range (k+1),
      ((monomial dist (X^changes : Polynomial ℤ)).coeff r).coeff j) =
      if dist=r ∧ changes≤k then (1:ℤ) else 0 := by
    by_cases hr : dist=r
    · subst r; simp [coeff_X_pow]
    · simp [coeff_monomial,hr]
  simp_rw [inner]
  by_cases hc : changes≤k <;> simp [hc]

/-- A cumulative coefficient extraction gives the original linear-cutoff volume for
every nonempty length, every even cutoff and every Hamming radius. -/
theorem even_volume_from_trace {n : Nat} (y : Word (n+1)) (k d : Nat) (hk : k%2=0) :
    box k d (polynomial y) = (WangEight.Original.volume (n+1) k d y : ℤ) := by
  rw [polynomial,trace_generating,map_sum,WangEight.Original.volume,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  rw [box_term]
  simp only [← marks_cutoff x k hk]
  split_ifs <;> simp

/-- Expand an ordered run list to its ordinary bit list; consecutive runs need not alternate. -/
def runBits (runs : List (Bool × Nat)) : List Bool :=
  runs.flatMap fun p => List.replicate p.2 p.1

/-- Replace every repeated bit by the corresponding power of its transfer. -/
def runProduct (t q : R) (runs : List (Bool × Nat)) : Matrix (Fin 2) (Fin 2) R :=
  (runs.map fun p => (transfer p.1 t q)^p.2).prod

theorem product_asWord (t q : R) (xs : List Bool) :
    product t q (asWord xs) = (xs.map (fun b => transfer b t q)).prod := by
  unfold product
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have bit (v : Bool) : decide ((if v then (1 : Fin 2) else 0) = 1) = v := by
      cases v <;> decide
    simp only [List.getElem_ofFn,List.getElem_map,asWord]
    exact congrArg (fun b => transfer b t q) (bit _)

theorem run_product_eq (t q : R) (runs : List (Bool × Nat)) :
    product t q (asWord (runBits runs)) = runProduct t q runs := by
  rw [product_asWord]
  induction runs with
  | nil => simp [runBits,runProduct]
  | cons p rest ih =>
    obtain ⟨b,l⟩ := p
    simpa [runBits,runProduct,List.map_replicate,List.prod_replicate] using
      congrArg (fun M => (transfer b t q)^l * M) ih

/-- Run-length form of the original-volume theorem, including all run powers. -/
theorem even_run_volume (runs : List (Bool × Nat)) (hn : 0 < (runBits runs).length)
    (k d : Nat) (hk : k%2=0) :
    box k d (Matrix.trace (runProduct (C (X : Polynomial ℤ)) (X : Enumerator) runs)) =
      (WangEight.Original.volume (runBits runs).length k d (asWord (runBits runs)) : ℤ) := by
  have all {n : Nat} (h : 0<n) (y : Word n) :
      box k d (polynomial y) = (WangEight.Original.volume n k d y : ℤ) := by
    cases n with
    | zero => omega
    | succ n => exact even_volume_from_trace y k d hk
  simpa only [polynomial,run_product_eq] using all hn (asWord (runBits runs))

end WangSorting.TraceBridge
