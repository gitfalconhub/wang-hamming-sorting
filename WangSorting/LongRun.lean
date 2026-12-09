import WangSorting.TraceBridge
import WangSorting.Theorem

namespace WangSorting.LongRun

noncomputable section

open Finset Polynomial WangSorting.TraceBridge WangSorting.RunDifferences

private abbrev T : Enumerator := C (X : Polynomial ℤ)
private abbrev Q : Enumerator := X

private theorem box_shift_q (k d : Nat) (p : Enumerator) :
    box k (d+1) (Q*p) = box k d p := by
  rw [box_apply,box_apply,sum_range_succ']
  simp [Q]

private theorem box_shift_t (k d : Nat) (p : Enumerator) :
    box (k+2) d (T^2 * p) = box k d p := by
  rw [box_apply,box_apply]
  apply sum_congr rfl
  intro r _
  simp only [T,← map_pow, coeff_C_mul]
  rw [show k+2+1=2+(k+1) by omega,sum_range_add]
  have first : (∑ j ∈ range 2, ((X : Polynomial ℤ)^2 * p.coeff r).coeff j) = 0 := by
    apply sum_eq_zero; intro j hj
    simp [coeff_X_pow_mul', Nat.not_le.mpr (mem_range.mp hj)]
  rw [first,zero_add]
  apply sum_congr rfl
  intro j _
  rw [Nat.add_comm, coeff_X_pow_mul]

private def matrices (xs : List Bool) : Matrix (Fin 2) (Fin 2) Enumerator :=
  (xs.map fun b => transfer b T Q).prod

private def polynomialAt (u v : List Bool) (b : Bool) (L : Nat) : Enumerator :=
  Matrix.trace (matrices u * (transfer b T Q)^L * matrices v)

/-- Insert `L` copies of one bit between two fixed lists. -/
def insertRun (u v : List Bool) (b : Bool) (L : Nat) : List Bool :=
  u ++ List.replicate L b ++ v

/-- Signed arithmetic on the original integer-valued word count. -/
def value (xs : List Bool) (k d : Nat) : ℤ :=
  WangEight.Original.volume xs.length k d (asWord xs)

/-- The sorted-minus-original volume at the prescribed cutoff and radius. -/
def gap (xs : List Bool) (k d : Nat) : ℤ := value (sortedWord xs) k d - value xs k d

private theorem poly_box_word (u v : List Bool) (b : Bool) (L k d : Nat) (hk : k%2=0)
    (h : 0 < (insertRun u v b L).length) :
    box k d (polynomialAt u v b L) = value (insertRun u v b L) k d := by
  have source {n : Nat} (y : WangEight.Words.Word n) (hn : 0<n) :
      box k d (polynomial y) = (WangEight.Original.volume n k d y : ℤ) := by
    cases n with
    | zero => omega
    | succ n => exact even_volume_from_trace y k d hk
  have hp : polynomial (asWord (insertRun u v b L)) = polynomialAt u v b L := by
    unfold polynomial polynomialAt
    rw [product_asWord]
    congr 1
    simp only [matrices,insertRun,List.map_append,List.prod_append,
      List.map_replicate,List.prod_replicate]
  rw [← hp]
  exact source (asWord (insertRun u v b L)) h

private theorem matrix_recurrence (b : Bool) (L : Nat) :
    let M := transfer b T Q
    M^(L+2)-M^(L+1) = Q • (M^(L+1)-M^L) + (Q*T^2) • M^L := by
  dsimp only
  let M := transfer b T Q
  have h := transfer_difference b T Q
  change M*(M-1)=Q • (M-(1-T^2) • 1) at h
  have hs : (1-T^2 : Enumerator) • (1 : Matrix (Fin 2) (Fin 2) Enumerator) =
      1 - (T^2 : Enumerator) • 1 := by
    simpa only [one_smul] using (sub_smul (1 : Enumerator) (T^2) (1 : Matrix (Fin 2) (Fin 2) Enumerator))
  have h' : M-(1-T^2) • 1 = (M-1) + T^2 • 1 := by rw [hs]; abel
  rw [h',smul_add,smul_smul] at h
  calc
    M^(L+2)-M^(L+1) = M^L * (M*(M-1)) := by rw [mul_sub,mul_one,mul_sub,← mul_assoc,← pow_succ,← pow_succ]
    _ = _ := by rw [h,mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_sub,mul_one,← pow_succ]

private theorem poly_recurrence (u v : List Bool) (b : Bool) (L : Nat) :
    let p := polynomialAt u v b
    p (L+2) - p (L+1) = Q * ((p (L+1) - p L) + T^2 * p L) := by
  dsimp only
  unfold polynomialAt
  rw [← Matrix.trace_sub,← sub_mul,← mul_sub,matrix_recurrence]
  simp only [mul_add,Matrix.mul_smul,add_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,
    smul_eq_mul,mul_sub,sub_mul,Matrix.trace_sub]
  ring

private theorem value_step (u v : List Bool) (b : Bool) (L k d : Nat) (hk : k%2=0)
    (hn : 0 < (insertRun u v b L).length) :
    let V := fun l k d => value (insertRun u v b l) k d
    V (L+2) (k+2) (d+1) - V (L+1) (k+2) (d+1) =
      V (L+1) (k+2) d - V L (k+2) d + V L k d := by
  have hn' (j : Nat) (hj : L≤j) : 0 < (insertRun u v b j).length := by
    simp [insertRun] at hn ⊢; omega
  have hh := congrArg (box (k+2) (d+1)) (poly_recurrence u v b L)
  simp only [map_sub,box_shift_q,map_add,box_shift_t] at hh
  have he := show (k+2)%2=0 by omega
  rw [poly_box_word _ _ _ (L+2) _ _ he (hn' _ (by omega)),
      poly_box_word _ _ _ (L+1) _ _ he (hn' _ (by omega)),
      poly_box_word _ _ _ (L+1) _ d he (hn' _ (by omega)),
      poly_box_word _ _ _ L _ d he hn, poly_box_word _ _ _ L k d hk hn] at hh
  exact hh

private def leftSorted (u v : List Bool) := List.replicate ((u++v).count true) true
private def rightSorted (u v : List Bool) := List.replicate ((u++v).count false) false

private theorem sorted_insert (u v : List Bool) (b : Bool) (L : Nat) :
    sortedWord (insertRun u v b L) = insertRun (leftSorted u v) (rightSorted u v) b L := by
  cases b <;>
    simp [sortedWord,insertRun,leftSorted,rightSorted,List.count_replicate,List.append_assoc] <;> omega

private theorem sorted_pos (u v : List Bool) (b : Bool) (L : Nat)
    (hn : 0 < (insertRun u v b L).length) :
    0 < (insertRun (leftSorted u v) (rightSorted u v) b L).length := by
  rw [← sorted_insert,word_length_counts,count_sorted_false,count_sorted_true,← word_length_counts]
  exact hn

/-- For every even cutoff `k+2`, an increase in run length obeys this exact
recurrence in Wang's original sorting gap. No proper-radius bound is needed. -/
theorem gap_step (u v : List Bool) (b : Bool) (L k d : Nat) (hk : k%2=0)
    (hn : 0 < (insertRun u v b L).length) :
    let D := fun l k d => gap (insertRun u v b l) k d
    D (L+2) (k+2) (d+1) - D (L+1) (k+2) (d+1) =
      D (L+1) (k+2) d - D L (k+2) d + D L k d := by
  have h1 := value_step u v b L k d hk hn
  have h2 := value_step (leftSorted u v) (rightSorted u v) b L k d hk (sorted_pos u v b L hn)
  simp only [gap,sorted_insert] at *
  omega

/-- The recurrence also includes the degenerate case with empty prefix, suffix
and initial run, where all the centers involved are constant. -/
theorem gap_step_all (u v : List Bool) (b : Bool) (L k d : Nat) (hk : k%2=0) :
    let D := fun l k d => gap (insertRun u v b l) k d
    D (L+2) (k+2) (d+1) - D (L+1) (k+2) (d+1) =
      D (L+1) (k+2) d - D L (k+2) d + D L k d := by
  by_cases h : 0 < (insertRun u v b L).length
  · exact gap_step u v b L k d hk h
  simp [insertRun] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  cases b <;> simp [gap,insertRun,sortedWord]

private theorem value_at_zero (u v : List Bool) (b : Bool) (L k : Nat) (hk : k%2=0) :
    value (insertRun u v b (L+2)) k 0 = value (insertRun u v b (L+1)) k 0 := by
  have hh := congrArg (box k 0) (poly_recurrence u v b L)
  have vanish (p : Enumerator) : box k 0 (Q*p) = 0 := by
    simpa [Q] using box_X_pow_mul_zero k 0 1 (by decide) p
  simp only [map_sub,vanish,sub_eq_zero] at hh
  simpa only [poly_box_word u v b (L+2) k 0 hk (by simp [insertRun]),
    poly_box_word u v b (L+1) k 0 hk (by simp [insertRun])] using hh

private theorem gap_at_zero (u v : List Bool) (b : Bool) (L : Nat) :
    gap (insertRun u v b (L+2)) 4 0 = gap (insertRun u v b (L+1)) 4 0 := by
  simp only [gap,sorted_insert,value_at_zero _ _ _ L 4 (by decide)]

private theorem gap_zero_cutoff (xs : List Bool) (d : Nat) (hp : 2*d<xs.length) :
    gap xs 0 d = 0 := by
  have hl : (sortedWord xs).length=xs.length := by
    rw [word_length_counts (sortedWord xs), count_sorted_false,count_sorted_true,← word_length_counts]
  have sum0 (ys : List Bool) (hy : 2*d<ys.length) :
      value ys 0 d = (Boundary.cutScore ys.length 0 d ((ys.count false : ℤ)-ys.count true) [] : ℤ) := by
    let f := Boundary.cutScore ys.length 0 d ((ys.count false : ℤ) - ys.count true)
    have hf : f = fun l => if l=[] then f [] else 0 := by
      funext l
      cases l with
      | nil => simp
      | cons a l => simp [f, Boundary.cutScore]
    unfold value
    rw [even_volume_list ys 0 d (by decide) hy]
    change (((heightsFrom 0 ys).sublists.map f).sum : ℤ) = f []
    conv_lhs => rw [hf]
    exact_mod_cast empty_sublists_sum (f []) (heightsFrom 0 ys)
  rw [gap,sum0 _ (hl ▸ hp),sum0 xs hp,hl,count_sorted_false,count_sorted_true,sub_self]

/-- For proper radius, extending a sufficiently long run leaves the cutoff-two gap unchanged. -/
theorem stable_cutoff_two (u v : List Bool) (b : Bool) (L d : Nat) (hl : d+1≤L)
    (hp : 2*d<(insertRun u v b L).length) :
    gap (insertRun u v b (L+1)) 2 d = gap (insertRun u v b L) 2 d := by
  induction d generalizing L with
  | zero =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
    simp only [gap,sorted_insert,value_at_zero _ _ _ j 2 (by decide)]
  | succ d ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
    have hp' : 2*d<(insertRun u v b j).length := by simp [insertRun] at hp ⊢; omega
    have prev := ih j (by omega) hp'
    have hrec := gap_step u v b j 0 d (by decide) (by omega)
    dsimp only at hrec
    rw [gap_zero_cutoff _ d hp'] at hrec
    norm_num1 at hrec
    change gap (insertRun u v b (j+2)) 2 (d+1) = gap (insertRun u v b (j+1)) 2 (d+1)
    omega

/-- The exact gain from extending a sufficiently long run equals the sum of the
cutoff-two gaps of the same unextended word at all lower radii. -/
theorem exact_cutoff_four (u v : List Bool) (b : Bool) (L d : Nat) (hl : d+1≤L)
    (hp : 2*d<(insertRun u v b L).length) :
    gap (insertRun u v b (L+1)) 4 d - gap (insertRun u v b L) 4 d =
      ∑ j ∈ range d, gap (insertRun u v b L) 2 j := by
  induction d generalizing L with
  | zero =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
    simp [gap_at_zero]
  | succ d ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
    have hp' : 2*d<(insertRun u v b j).length := by simp [insertRun] at hp ⊢; omega
    have prev := ih j (by omega) hp'
    have hrec := gap_step u v b j 2 d (by decide) (by omega)
    dsimp only at hrec
    norm_num1 at hrec
    change gap (insertRun u v b (j+2)) 4 (d+1) - gap (insertRun u v b (j+1)) 4 (d+1) = _
    rw [hrec,prev,← sum_range_succ]
    apply sum_congr rfl
    intro r hr
    have hr' := mem_range.mp hr
    exact (stable_cutoff_two u v b j r (by omega) (by omega)).symm

/-- Extending an existing run of length at least `d+1` cannot decrease the cutoff-four
sorting gap at any proper Hamming radius. Prefix and suffix can be chosen arbitrarily. -/
theorem monotone_cutoff_four (u v : List Bool) (b : Bool) (L d : Nat) (hL : d+1≤L)
    (hp : 2*d < (insertRun u v b L).length) :
    gap (insertRun u v b L) 4 d ≤ gap (insertRun u v b (L+1)) 4 d := by
  rw [← sub_nonneg,exact_cutoff_four u v b L d hL hp]
  apply sum_nonneg
  intro j hj
  have hj' := mem_range.mp hj
  apply sub_nonneg.mpr
  unfold value
  exact_mod_cast sorted_volume_two_list (insertRun u v b L) j (by omega)

end

end WangSorting.LongRun
