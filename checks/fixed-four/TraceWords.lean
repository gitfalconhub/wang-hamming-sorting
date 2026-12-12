import WangSorting.TraceBridge

/-! # Marked one-sites in the ordinary binary volume

The starting trace identity is WangSorting.TraceBridge.even_volume_from_trace.
Expand a true transfer as the adjugate of the false transfer plus a marked
swap weighted by the change variable. Everything stays polynomial, even for
a word with more ones than zeros. -/

namespace WangSorting.TraceWords

open Finset Polynomial WangSorting.RunDifferences WangSorting.TraceBridge

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

section Algebra

variable {R : Type*} [CommRing R] (t q : R)

def adj : Mat R := !![q, -(t*q); -t, 1]

def marked (z : R) : Mat R := !![0, 1+z; 1+z, 0]

theorem split_true : transfer true t q = adj t q + t • marked q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transfer,adj,marked] <;> ring

theorem commute_adj : Commute (transfer false t q) (adj t q) := by
  show transfer false t q * adj t q = adj t q * transfer false t q
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transfer,adj,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

/-- Grade j chooses exactly j true positions to supply a swap.
The factor t^j is extracted separately. -/
def grade : List Bool → ℕ → Mat R
  | [], 0 => 1
  | [], _+1 => 0
  | false :: xs, j => transfer false t q * grade xs j
  | true :: xs, 0 => adj t q * grade xs 0
  | true :: xs, j+1 => adj t q * grade xs (j+1) + marked q * grade xs j

def partialSum (xs : List Bool) (n : ℕ) : Mat R :=
  ∑ j ∈ range n, t^j • grade t q xs j

private theorem partial_true (xs : List Bool) (k : ℕ) :
    partialSum t q (true :: xs) (k+1) =
      adj t q * partialSum t q xs (k+1) + t • (marked q * partialSum t q xs k) := by
  unfold partialSum
  rw [sum_range_succ', sum_range_succ' (fun j => t^j • grade t q xs j)]
  simp only [grade,smul_add,sum_add_distrib,mul_add,mul_sum,mul_smul_comm,
    smul_sum,smul_smul,pow_succ']
  abel

/-- All terms omitted from the first k+1 grades are divisible by t^(k+1). -/
theorem expand_product (xs : List Bool) (k : ℕ) :
    ∃ M : Mat R, (xs.map (fun b => transfer b t q)).prod =
      partialSum t q xs (k+1) + t^(k+1) • M := by
  induction xs with
  | nil =>
    refine ⟨0, ?_⟩
    simp [partialSum,sum_range_succ',grade]
  | cons b xs ih =>
    obtain ⟨M,hm⟩ := ih
    rw [List.map_cons,List.prod_cons,hm]
    cases b with
    | false =>
      refine ⟨transfer false t q * M, ?_⟩
      simp only [partialSum,grade,mul_add,mul_sum,mul_smul_comm]
    | true =>
      refine ⟨transfer true t q * M + marked q * grade t q xs k, ?_⟩
      have he : partialSum t q xs (k+1) =
          partialSum t q xs k + t^k • grade t q xs k := sum_range_succ _ _
      rw [partial_true, mul_add, split_true, add_mul, smul_mul_assoc, he]
      simp only [add_mul,mul_add,mul_smul_comm,smul_mul_assoc,smul_add,smul_smul,pow_succ']
      abel

def basis (z w : ℕ) := (transfer false t q)^z * (adj t q)^w

private theorem push_false (z w : ℕ) (M : Mat R) (ha : Commute M (transfer false t q)) :
    basis t q z w * (M * transfer false t q) = basis t q (z+1) w * M := by
  rw [ha.eq,← mul_assoc,basis,basis,mul_assoc ((transfer false t q)^z),
    ((commute_adj t q).symm.pow_left w).eq, ← mul_assoc, pow_succ]

private theorem push_true (z w : ℕ) (M : Mat R) (hb : Commute M (adj t q)) :
    basis t q z w * (M * adj t q) = basis t q z (w+1) * M := by
  rw [hb.eq,← mul_assoc,basis,basis,mul_assoc ((transfer false t q)^z),pow_succ]

theorem grade_zero (xs : List Bool) :
    grade t q xs 0 = basis t q (xs.count false) (xs.count true) := by
  induction xs with
  | nil => simp [grade,basis]
  | cons b xs ih =>
    cases b with
    | false => simp [grade,ih,basis,pow_succ',mul_assoc]
    | true =>
      simp only [grade,ih,List.count_cons]
      simp [basis,pow_succ',← mul_assoc,((commute_adj t q).symm.pow_right _).eq]

private theorem grade_one_context (xs : List Bool) (M : Mat R)
    (ha : Commute M (transfer false t q)) (hb : Commute M (adj t q)) :
    Matrix.trace (grade t q xs 1 * M) =
    xs.count true • Matrix.trace (marked q * (basis t q (xs.count false) (xs.count true - 1) * M)) := by
  induction xs generalizing M with
  | nil => simp [grade]
  | cons b xs ih =>
    cases b with
    | false =>
      rw [grade,mul_assoc,Matrix.trace_mul_comm,mul_assoc,
        ih (M * transfer false t q) (ha.mul_left (Commute.refl _)) (hb.mul_left (commute_adj t q)),
        push_false t q _ _ _ ha]
      simp
    | true =>
      rw [grade,add_mul,Matrix.trace_add,mul_assoc,Matrix.trace_mul_comm,mul_assoc,
        ih (M * adj t q) (ha.mul_left (commute_adj t q).symm) (hb.mul_left (Commute.refl _)),
        push_true t q _ _ _ hb,grade_zero,mul_assoc]
      simp only [List.count_cons]
      cases h : xs.count true <;> simp [add_mul]

theorem trace_one (xs : List Bool) :
    Matrix.trace (grade t q xs 1) =
    xs.count true • Matrix.trace (marked q * basis t q (xs.count false) (xs.count true - 1)) := by
  simpa using grade_one_context t q xs 1 (Commute.one_left _) (Commute.one_left _)

end Algebra

noncomputable section

/-- The inner indeterminate counts circular changes. -/
def T : Enumerator := C (X : Polynomial ℤ)

/-- A term whose explicit swap factors exceed the cutoff contributes nothing. -/
theorem box_high (k d j : ℕ) (h : k < j) (p : Enumerator) :
    box k d (T^j * p) = 0 := by
  rw [box_apply,T,← map_pow]
  apply sum_eq_zero
  intro r _
  rw [coeff_C_mul]
  apply sum_eq_zero
  intro u hu
  have := mem_range.mp hu
  simp [coeff_X_pow_mul',show ¬j ≤ u by omega]

/-- Removing the j marked factors shifts the change cutoff from k to k-j. -/
theorem box_shift (k d j : ℕ) (h : j ≤ k) (p : Enumerator) :
    box k d (T^j * p) = box (k-j) d p := by
  rw [box_apply,box_apply,T,← map_pow]
  apply sum_congr rfl
  intro r _
  rw [coeff_C_mul,show k+1 = j+(k-j+1) by omega,sum_range_add]
  have hz : (∑ u ∈ range j, (X^j * p.coeff r).coeff u) = 0 := by
    apply sum_eq_zero
    intro u hu
    simp [coeff_X_pow_mul',not_le.mpr (mem_range.mp hu)]
  rw [hz,zero_add]
  apply sum_congr rfl
  intro u _
  simp [coeff_X_pow_mul']

/-- Contribution of exactly j marked true sites, after removing t^j. -/
def part (k d : ℕ) (xs : List Bool) (j : ℕ) : ℤ :=
  box (k-j) d (Matrix.trace (grade T X xs j))

def actual (xs : List Bool) (k d : ℕ) : ℤ :=
  WangEight.Original.volume xs.length k d (asWord xs)

/-- For the original volume, the finite expansion holds at every even cutoff,
including zero, and at every radius. -/
theorem actual_eq_parts (xs : List Bool) (hn : 0 < xs.length) (k d : ℕ) (hk : k % 2 = 0) :
    actual xs k d = ∑ j ∈ range (k+1), part k d xs j := by
  have vol {n : ℕ} (h : 0 < n) (y : WangEight.Words.Word n) :
      box k d (polynomial y) = (WangEight.Original.volume n k d y : ℤ) := by
    cases n with
    | zero => omega
    | succ n => exact even_volume_from_trace y k d hk
  obtain ⟨M,hM⟩ := expand_product T (X : Enumerator) xs k
  rw [actual,← vol hn (asWord xs),polynomial,product_asWord]
  change box k d (Matrix.trace (xs.map (fun b => transfer b T X)).prod) = _
  rw [hM,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,map_add,
    box_high k d (k+1) (by omega),add_zero,partialSum,Matrix.trace_sum,map_sum]
  apply sum_congr rfl
  intro j hj
  rw [Matrix.trace_smul,smul_eq_mul]
  exact box_shift k d j (Nat.le_of_lt_succ (mem_range.mp hj)) _

/-- Equal length and equal weight make grades zero and one cancel, at any
positive even cutoff. The sum starts at grade two. -/
theorem actual_gap (xs ys : List Bool) (hn : 0 < xs.length)
    (hlen : xs.length = ys.length) (hw : xs.count true = ys.count true)
    (k d : ℕ) (hk : k % 2 = 0) :
    actual xs (k+2) d - actual ys (k+2) d =
      ∑ j ∈ range (k+1), (part (k+2) d xs (j+2) - part (k+2) d ys (j+2)) := by
  have hz : xs.count false = ys.count false := by
    have := word_length_counts xs
    have := word_length_counts ys
    omega
  have h0 : part (k+2) d xs 0 = part (k+2) d ys 0 := by
    simp only [part,grade_zero,hz,hw]
  have h1 : part (k+2) d xs 1 = part (k+2) d ys 1 := by
    simp only [part,trace_one,hz,hw]
  have he : (k+2) % 2 = 0 := by omega
  rw [actual_eq_parts xs hn _ d he,actual_eq_parts ys (by omega) _ d he,← sum_sub_distrib,
    sum_range_succ',sum_range_succ']
  simp only [h0,h1,sub_self,add_zero]

/-- The exact three surviving contributions in the cutoff-four problem. -/
theorem actual_gap_four (xs ys : List Bool) (hn : 0 < xs.length)
    (hlen : xs.length = ys.length) (hw : xs.count true = ys.count true) (d : ℕ) :
    actual xs 4 d - actual ys 4 d =
      (part 4 d xs 2 - part 4 d ys 2) + (part 4 d xs 3 - part 4 d ys 3) +
      (part 4 d xs 4 - part 4 d ys 4) := by
  rw [actual_gap xs ys hn hlen hw 2 d (by decide)]
  simp [sum_range_succ]
  abel

end

end WangSorting.TraceWords
