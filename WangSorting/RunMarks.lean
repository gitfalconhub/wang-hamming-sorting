import WangSorting.TraceBridge
import WangSorting.RunProfiles

namespace WangSorting.RunProfiles

open Polynomial Finset WangSorting.TraceBridge WangSorting.RunDifferences
open WangSorting.Flips WangEight.Words

noncomputable section

private abbrev P := Polynomial ℤ

private abbrev bitMatrix (b : Bool) : Matrix (Fin 2) (Fin 2) P := transfer b X 0

private theorem bit_idempotent (b : Bool) :
    bitMatrix b * bitMatrix b = bitMatrix b := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [transfer, Matrix.mul_apply, Fin.sum_univ_two]

private theorem bit_power (b : Bool) (l : Nat) (h : 0 < l) :
    bitMatrix b ^ l = bitMatrix b := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  clear h
  induction l with
  | zero => simp
  | succ l ih => rw [pow_succ, ih, bit_idempotent]

private abbrev pairMatrix (b : Bool) := bitMatrix b * bitMatrix (!b)

private theorem pair_square (b : Bool) :
    pairMatrix b * pairMatrix b = (X^2 : P) • pairMatrix b := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [transfer, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, pow_succ] <;> ring_nf

private theorem trace_pair (b : Bool) : Matrix.trace (pairMatrix b) = (X^2 : P) := by
  cases b <;> simp [Matrix.trace, transfer, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

private theorem pair_power (b : Bool) (l : Nat) :
    pairMatrix b ^ (l+1) = (X^(2*l) : P) • pairMatrix b := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ih, Matrix.smul_mul, pair_square, smul_smul, ← pow_add]
    rw [show 2*l+2 = 2*(l+1) by omega]


private theorem profile_product_general (b : Bool) (ls : List Nat) (m : Nat) (odd : Bool)
    (hlen : ls.length = 2*m + if odd then 1 else 0) (hpos : ∀ l ∈ ls, 0 < l) :
    product (X : P) 0 (asWord (word b ls)) = pairMatrix b ^ m * (if odd then bitMatrix b else 1) := by
  induction m generalizing ls with
  | zero =>
    cases odd with
    | false =>
      have hnil : ls = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      simp [hnil, word, product_asWord]
    | true =>
      rcases ls with _ | ⟨l, _ | ⟨a, rest⟩⟩
      · simp at hlen
      · have hl := hpos l (by simp)
        simp [word, product_asWord, List.map_replicate, List.prod_replicate, bit_power _ _ hl]
      · simp at hlen
  | succ m ih =>
    rcases ls with _ | ⟨u, _ | ⟨v, rest⟩⟩
    · cases odd <;> simp at hlen
    · cases odd with
      | false =>
        simp at hlen
        omega
      | true => simp at hlen
    have hu := hpos u (by simp)
    have hv := hpos v (by simp)
    have he := ih rest (by simp at hlen; omega) (fun l hl => hpos l (by simp [hl]))
    rw [product_asWord] at he ⊢
    rw [show word b (u::v::rest) =
        List.replicate u b ++ (List.replicate v (!b) ++ word b rest) by
          simp only [word, Bool.not_not]]
    simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
      bit_power _ _ hu, bit_power _ _ hv, he, pow_succ', pairMatrix, mul_assoc]

private theorem profile_product (b : Bool) (ls : List Nat) (m : Nat)
    (hlen : ls.length = 2*m) (hpos : ∀ l ∈ ls, 0 < l) :
    product (X : P) 0 (asWord (word b ls)) = pairMatrix b ^ m := by
  simpa using profile_product_general b ls m false (by simpa using hlen) hpos

private theorem trace_no_mismatches {n : Nat} (y : Word (n+1)) :
    Matrix.trace (product (X : P) 0 y) = (X : P)^(marks y).card := by
  rw [trace_generating]
  rw [sum_eq_single y]
  · simp
  · intro b _ h
    have hp : hammingDist b y ≠ 0 := by simpa using h
    simp [zero_pow hp]
  · simp

/-- A positive even profile has exactly one circular change per run. -/
theorem marks_even_profile (b : Bool) (ls : List Nat)
    (hn : 0 < (word b ls).length) (heven : ls.length % 2 = 0)
    (hpos : ∀ l ∈ ls, 0 < l) :
    letI : NeZero (word b ls).length := ⟨by omega⟩
    (marks (asWord (word b ls))).card = ls.length := by
  let _ : NeZero (word b ls).length := ⟨by omega⟩
  have hm : 0 < ls.length := by
    cases ls with
    | nil => simp [word] at hn
    | cons l rest => simp
  let k := ls.length / 2 - 1
  have hk : ls.length = 2*(k+1) := by dsimp [k]; omega
  have traceSrc {n : Nat} (y : Word n) [NeZero n] :
      Matrix.trace (product (X : P) 0 y) = (X : P)^(marks y).card := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact trace_no_mismatches y
  have eq := traceSrc (asWord (word b ls))
  rw [profile_product b ls (k+1) hk hpos, pair_power, Matrix.trace_smul,
    trace_pair, smul_eq_mul, ← pow_add] at eq
  have degrees := congrArg natDegree eq
  simp only [natDegree_X_pow] at degrees
  omega


private def sumEntries (M : Matrix (Fin 2) (Fin 2) P) : P := (∑ i, ∑ j, M i j)

private theorem entry_sum_no_mismatches {n : Nat} (y : Word (n+1)) :
    sumEntries (product (X : P) 0 y) = (1+X) * (X : P)^(jumps y) := by
  rw [sumEntries, entry_sum_generating]
  congr 1
  rw [sum_eq_single y]
  · simp
  · intro b _ h
    have hp : hammingDist b y ≠ 0 := by simpa using h
    simp [zero_pow hp]
  · simp

private theorem sumEntries_alt (b : Bool) (m : Nat) :
    sumEntries (pairMatrix b ^ m * bitMatrix b) = (1+X) * (X : P)^(2*m) := by
  cases m with
  | zero =>
    cases b <;> simp [sumEntries, transfer, Fin.sum_univ_two, add_comm]
  | succ m =>
    rw [pair_power, Matrix.smul_mul]
    have elem : sumEntries (pairMatrix b * bitMatrix b) = (1+X)*(X : P)^2 := by
      cases b <;>
        simp [sumEntries, transfer, Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;> ring_nf
    calc
      _ = (X : P)^(2*m) * sumEntries (pairMatrix b * bitMatrix b) := by
        simp [sumEntries, Matrix.smul_apply, smul_eq_mul, mul_add]
      _ = (1+X)*(X : P)^(2*(m+1)) := by
        rw [elem, show 2*(m+1) = 2*m+2 by omega, pow_add]
        ring

/-- Odd positive run profiles have precisely one fewer original linear jump
than their number of runs, including the singleton profile. -/
theorem jumps_odd_profile (b : Bool) (ls : List Nat) (m : Nat)
    (hlen : ls.length = 2*m+1) (hpos : ∀ l ∈ ls, 0 < l) :
    WangEight.Original.jumps (asWord (word b ls)) = 2*m := by
  have hn : 0 < (word b ls).length := by
    cases ls with
    | nil => simp at hlen
    | cons l ls =>
      have hp := hpos l (by simp)
      simp only [word_length, List.sum_cons]
      omega
  have source {n : Nat} (h : 0<n) (y : Word n) :
      sumEntries (product (X : P) 0 y) = (1+X)*(X : P)^(WangEight.Original.jumps y) := by
    cases n with
    | zero => omega
    | succ n => simpa only [WangEight.Original.jumps_eq] using entry_sum_no_mismatches y
  have eq := source hn (asWord (word b ls))
  rw [profile_product_general b ls m true (by simpa using hlen) hpos] at eq
  change sumEntries (pairMatrix b ^ m * bitMatrix b) = _ at eq
  rw [sumEntries_alt] at eq
  have hne : (1+X : P) ≠ 0 := by
    intro hn
    have hcoeff := congrArg (fun p : P => p.coeff 1) hn
    norm_num [Polynomial.coeff_one] at hcoeff
  have powers := mul_left_cancel₀ hne eq
  have deg := congrArg natDegree powers
  simpa only [natDegree_X_pow] using deg.symm

end

end WangSorting.RunProfiles
