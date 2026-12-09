import WangEight.Correlation

/-! At odd length the six-change family is invariant under cyclic rotation.
Choose an orientation with positive total spin and place a positive letter last. -/
namespace WangEight.Normalization
open WangEight.Words WangEight.Cuts Finset

def totalSpin {n : ℕ} (x : Word n) : ℤ := ∑ i, spin (x i)

def rotate {n : ℕ} (k : Fin (n+1)) (x : Word (n+1)) : Word (n+1) := fun i => x (i+k)

def rotateEquiv {n : ℕ} (k : Fin (n+1)) : Word (n+1) ≃ Word (n+1) where
  toFun := rotate k
  invFun := rotate (-k)
  left_inv x := by funext i; simp [rotate]
  right_inv x := by funext i; simp [rotate]

def circular {n : ℕ} (x : Word (n+1)) : ℕ :=
  ∑ i, if x i ≠ x (i+1) then 1 else 0

private theorem succ_eq {n : ℕ} (i : Fin n) : i.castSucc + 1 = i.succ := by
  apply Fin.ext
  rw [Fin.val_add_one_of_lt (by simp)]
  rfl

private theorem wrap_eq (n : ℕ) : Fin.last n + 1 = 0 := by
  apply Fin.ext
  simp

theorem circular_eq_jumps {n : ℕ} (x : Word (n+1)) :
    circular x = jumps x + (if x (Fin.last n) ≠ x 0 then 1 else 0) := by
  rw [circular, Fin.sum_univ_castSucc]
  simp only [succ_eq, wrap_eq, jumps, Finset.sum_boole, Nat.cast_id]

theorem circular_is_even {n : ℕ} (x : Word (n+1)) : circular x % 2 = 0 := by
  let bit := fun i : Fin (n+1) => ((x i).val : ℤ)
  have next : ∑ i, bit (i+1) = ∑ i, bit i := Equiv.sum_comp (Equiv.addRight (1 : Fin (n+1))) bit
  have localBit (a b : Fin 2) :
      (if a ≠ b then (1:ℤ) else 0) =
        2*(if a=0 ∧ b=1 then 1 else 0) - ((b.val:ℤ)-a.val) := by
    fin_cases a <;> fin_cases b <;> decide
  have eq : (circular x : ℤ) =
      2 * ∑ i : Fin (n+1), if x i=0 ∧ x (i+1)=1 then (1:ℤ) else 0 := by
    unfold circular
    push_cast
    simp_rw [localBit]
    simp only [sum_sub_distrib, ← mul_sum]
    change _ - (∑ i, bit (i+1) - ∑ i, bit i) = _
    rw [next]; ring
  omega

theorem jumps_six_iff_circular {n : ℕ} (x : Word (n+1)) : jumps x ≤ 6 ↔ circular x ≤ 6 := by
  have he := circular_is_even x
  have hj := circular_eq_jumps x
  split at hj <;> omega

theorem rotate_circular {n : ℕ} (k : Fin (n+1)) (x : Word (n+1)) :
    circular (rotate k x) = circular x := by
  unfold circular rotate
  simp_rw [show ∀ i : Fin (n+1), i+1+k=i+k+1 from fun i => by abel]
  exact Equiv.sum_comp (Equiv.addRight k) (fun i => if x i ≠ x (i+1) then 1 else 0)

theorem rotate_dist {n : ℕ} (k : Fin (n+1)) (x y : Word (n+1)) :
    hammingDist (rotate k x) (rotate k y) = hammingDist x y := by
  unfold hammingDist
  apply Finset.card_equiv (Equiv.addRight k)
  intro i
  change (i ∈ (univ : Finset (Fin (n+1))).filter (fun j => x (j+k) ≠ y (j+k))) ↔
    i+k ∈ (univ : Finset (Fin (n+1))).filter (fun j => x j ≠ y j)
  simp only [mem_filter,mem_univ,true_and]

theorem middle_rotate {n : ℕ} (d : ℕ) (k : Fin (n+1)) (y : Word (n+1)) :
    middle d (rotate k y) = middle d y := by
  symm
  apply Finset.card_equiv (rotateEquiv k)
  intro x
  simp only [mem_filter,mem_univ,true_and]
  change _ ↔ jumps (rotate k x) ≤ 6 ∧ _ ∧ _
  rw [jumps_six_iff_circular, jumps_six_iff_circular (rotate k x), rotate_circular]
  change _ ↔ _ ∧ d < hammingDist (rotate k x) (rotate k y) ∧ hammingDist (rotate k x) (rotate k y) + d < _
  rw [rotate_dist]

theorem middle_opposite {n : ℕ} (d : ℕ) (y : Word n) :
    middle d (opposite y) = middle d y := by
  symm
  apply Finset.card_equiv (show Word n ≃ Word n from ⟨opposite,opposite,mapBits_involutive _,mapBits_involutive _⟩)
  intro x
  simp only [mem_filter,mem_univ,true_and]
  change _ ↔ jumps (opposite x) ≤ 6 ∧ d < hammingDist (opposite x) (opposite y) ∧ hammingDist (opposite x) (opposite y) + d < _
  rw [opposite_jumps, show hammingDist (opposite x) (opposite y) = hammingDist x y from mapBits_dist _ x y]

theorem total_rotate {n : ℕ} (k : Fin (n+1)) (y : Word (n+1)) :
    totalSpin (rotate k y) = totalSpin y :=
  Equiv.sum_comp (Equiv.addRight k) (fun i => spin (y i))

theorem total_opposite {n : ℕ} (y : Word n) : totalSpin (opposite y) = -totalSpin y := by
  have flip (a : Fin 2) : spin (1-a) = -spin a := by fin_cases a <;> decide
  simp [totalSpin, opposite, mapBits, flip]

theorem total_eq {n : ℕ} (y : Word n) :
    totalSpin y = (n : ℤ) - 2*hammingDist (ones n) y := by
  simpa [totalSpin, corr, ones, spin] using corr_eq_distance (ones n) y

theorem odd_normalize (m : ℕ) (y : Word (2*m+1)) :
    ∃ z : Word (2*m+1), (∀ d, middle d z = middle d y) ∧
      0 < totalSpin z ∧ z (Fin.last (2*m)) = 1 := by
  have hnon : totalSpin y ≠ 0 := by have := total_eq y; push_cast at *; omega
  obtain ⟨v, hm, hpos⟩ : ∃ v : Word (2*m+1), (∀ d, middle d v=middle d y) ∧ 0<totalSpin v := by
    by_cases hp : 0 < totalSpin y
    · exact ⟨y,fun _ => rfl,hp⟩
    · exact ⟨opposite y, fun _ => middle_opposite _ _, by rw [total_opposite]; omega⟩
  obtain ⟨j,hj⟩ : ∃ j, v j=1 := by
    by_contra! hz
    simp [totalSpin, spin, hz] at hpos
    omega
  let k := j - Fin.last (2*m)
  refine ⟨rotate k v, fun d => (middle_rotate d _ _).trans (hm d), ?_, ?_⟩
  · rwa [total_rotate]
  · simpa [rotate,k] using hj

end WangEight.Normalization
