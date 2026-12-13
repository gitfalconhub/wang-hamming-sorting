import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel

/-!
The reciprocal reconstruction in Part II, over the coefficient ring R.
Indices are integers, so that the coefficient at i of multiplication by
1 - t² is exactly f i - f (i - 2), including at the left endpoint.

The inputs to `reconstruct` are zero coefficients in negative degrees,
reciprocity at formal degree 2b, and the low coefficients of (1 - t²)² L.
The trace calculation supplying those inputs is separate.
-/

namespace Wang.ReciprocalRebuild

variable {R : Type*} [CommRing R]

def stepSub (f : ℤ → R) (i : ℤ) : R := f i - f (i - 2)

def Mirror (c : ℤ) (f : ℤ → R) : Prop := ∀ i, f (c - i) = f i

/-- Coefficients of t^j. -/
def pulse (j i : ℤ) : R := if i = j then 1 else 0

/-- Multiply by the m-term geometric sum 1 + t² + ... + t^(2(m-1)). -/
def evenBox (m : ℕ) (f : ℤ → R) (i : ℤ) : R :=
  ∑ s ∈ Finset.range m, f (i - 2 * (s : ℤ))

theorem boxLast (m : ℕ) (f : ℤ → R) (i : ℤ) :
    evenBox (m + 1) f i = evenBox m f i + f (i - 2 * (m : ℤ)) := by
  unfold evenBox
  rw [Finset.sum_range_succ]

theorem diffBox (m : ℕ) (f : ℤ → R) (i : ℤ) :
    stepSub (evenBox m f) i = f i - f (i - 2 * (m : ℤ)) := by
  unfold stepSub
  induction m with
  | zero => simp [evenBox]
  | succ m ih =>
    rw [boxLast, boxLast,
      show i - 2 - 2 * (m : ℤ) = i - 2 * ((m + 1 : ℕ) : ℤ) by omega]
    calc
      _ = (evenBox m f i - evenBox m f (i - 2)) + f (i - 2 * (m : ℤ)) -
          f (i - 2 * ((m + 1 : ℕ) : ℤ)) := by abel
      _ = _ := by rw [ih, sub_add_cancel]

theorem boxFirst (m : ℕ) (f : ℤ → R) (i : ℤ) :
    evenBox (m + 1) f i = f i + evenBox m f (i - 2) := by
  rw [boxLast]
  calc
    _ = stepSub (evenBox m f) i + evenBox m f (i - 2) + f (i - 2 * (m : ℤ)) := by
      unfold stepSub
      rw [sub_add_cancel]
    _ = _ := by rw [diffBox]; abel

theorem boxMirror (m : ℕ) {f : ℤ → R} {c : ℤ} (h : Mirror c f) :
    Mirror (c + 2 * ((m : ℤ) - 1)) (evenBox m f) := by
  induction m with
  | zero =>
    intro i
    simp [evenBox]
  | succ m ih =>
    intro i
    rw [boxFirst, boxLast,
      show c + 2 * (((m + 1 : ℕ) : ℤ) - 1) - i - 2 =
        c + 2 * ((m : ℤ) - 1) - i by omega,
      show c + 2 * (((m + 1 : ℕ) : ℤ) - 1) - i =
        c - (i - 2 * (m : ℤ)) by omega,
      h (i - 2 * (m : ℤ)), ih i, add_comm]

theorem boxVanish (m : ℕ) {f : ℤ → R} (h : ∀ i, i < 0 → f i = 0) :
    ∀ i, i < 0 → evenBox m f i = 0 := by
  intro i hi
  unfold evenBox
  apply Finset.sum_eq_zero
  intro s _
  exact h _ (by omega)

/-- The four terms after multiplying by (1 - t²)². -/
theorem secondBox (a d : ℕ) (f : ℤ → R) (i : ℤ) :
    stepSub (stepSub (evenBox a (evenBox d f))) i =
      (f i - f (i - 2 * (d : ℤ))) -
      (f (i - 2 * (a : ℤ)) - f (i - 2 * (a : ℤ) - 2 * (d : ℤ))) := by
  calc
    _ = stepSub (evenBox d f) i - stepSub (evenBox d f) (i - 2 * (a : ℤ)) := by
      change stepSub (evenBox a (evenBox d f)) i -
        stepSub (evenBox a (evenBox d f)) (i - 2) = _
      rw [diffBox, diffBox]
      unfold stepSub
      rw [show i - 2 - 2 * (a : ℤ) = i - 2 * (a : ℤ) - 2 by omega]
      abel
    _ = _ := by rw [diffBox, diffBox]

def shortSide (b j : ℕ) : ℕ := (b - j) / 2 + 1

def longSide (b j : ℕ) : ℕ := (b - j + 1) / 2 + 1

/-- The j-th shifted product of the two even geometric sums. -/
def kernel (b j : ℕ) : ℤ → R :=
  evenBox (shortSide b j) (evenBox (longSide b j) (pulse (j : ℤ)))

theorem kernelMirror (b j : ℕ) (hj : j ≤ b) :
    Mirror (2 * (b : ℤ)) (kernel (R := R) b j) := by
  have hp : Mirror (2 * (j : ℤ)) (pulse (R := R) (j : ℤ)) := by
    intro i
    have he : 2 * (j : ℤ) - i = (j : ℤ) ↔ i = (j : ℤ) := by omega
    simp only [pulse, he]
  have h := boxMirror (shortSide b j) (boxMirror (longSide b j) hp)
  have hc : 2 * (j : ℤ) + 2 * ((longSide b j : ℤ) - 1) +
      2 * ((shortSide b j : ℤ) - 1) = 2 * (b : ℤ) := by
    unfold shortSide longSide
    omega
  rw [hc] at h
  exact h

theorem kernelVanish (b j : ℕ) :
    ∀ i, i < 0 → kernel (R := R) b j i = 0 := by
  unfold kernel
  apply boxVanish
  apply boxVanish
  intro i hi
  unfold pulse
  exact if_neg (by omega)

/-- In degrees 0 through b the double difference has just the j-th pulse. -/
theorem kernelTriangle (b j i : ℕ) (hj : j ≤ b) (hi : i ≤ b) :
    stepSub (stepSub (kernel (R := R) b j)) (i : ℤ) =
      if i = j then 1 else 0 := by
  have ha : (i : ℤ) - 2 * (shortSide b j : ℤ) ≠ (j : ℤ) := by
    unfold shortSide
    omega
  have hd : (i : ℤ) - 2 * (longSide b j : ℤ) ≠ (j : ℤ) := by
    unfold longSide
    omega
  have had : (i : ℤ) - 2 * (shortSide b j : ℤ) - 2 * (longSide b j : ℤ) ≠
      (j : ℤ) := by
    unfold shortSide longSide
    omega
  unfold kernel
  rw [secondBox]
  simp only [pulse, if_neg ha, if_neg hd, if_neg had, sub_zero]
  simp

def rebuild (b : ℕ) (P : ℕ → R) (i : ℤ) : R :=
  ∑ j ∈ Finset.range (b + 1), P j * kernel b j i

theorem rebuildMirror (b : ℕ) (P : ℕ → R) :
    Mirror (2 * (b : ℤ)) (rebuild b P) := by
  intro i
  unfold rebuild
  apply Finset.sum_congr rfl
  intro j hj
  rw [kernelMirror (R := R) b j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) i]

theorem rebuildVanish (b : ℕ) (P : ℕ → R) (i : ℤ) (hi : i < 0) :
    rebuild b P i = 0 := by
  unfold rebuild
  apply Finset.sum_eq_zero
  intro j _
  rw [kernelVanish b j i hi, mul_zero]

theorem rebuildTriangle (b : ℕ) (P : ℕ → R) (i : ℕ) (hi : i ≤ b) :
    stepSub (stepSub (rebuild b P)) (i : ℤ) = P i := by
  calc
    _ = ∑ j ∈ Finset.range (b + 1),
        P j * stepSub (stepSub (kernel b j)) (i : ℤ) := by
      simp only [stepSub, rebuild, mul_sub, Finset.sum_sub_distrib]
    _ = P i := by
      have him : i ∈ Finset.range (b + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single_of_mem i him]
      · rw [kernelTriangle b i i hi hi, if_pos rfl, mul_one]
      · intro j hj hji
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [kernelTriangle b j i hjb hi, if_neg (Ne.symm hji), mul_zero]

/-- Recover one low half from its first differences, starting below degree zero. -/
theorem recoverLow {b : ℕ} {f g : ℤ → R}
    (hneg : ∀ i, i < 0 → f i = g i)
    (hd : ∀ i, 0 ≤ i → i ≤ (b : ℤ) → stepSub f i = stepSub g i) :
    ∀ i, i ≤ (b : ℤ) → f i = g i := by
  have aux : ∀ n : ℕ, ∀ i : ℤ, i < (n : ℤ) → i ≤ (b : ℤ) → f i = g i := by
    intro n
    induction n with
    | zero =>
      intro i hi _
      exact hneg i (by omega)
    | succ n ih =>
      intro i hi hib
      by_cases hn : i < 0
      · exact hneg i hn
      · calc
          f i = stepSub f i + f (i - 2) := (sub_add_cancel _ _).symm
          _ = stepSub g i + g (i - 2) := by
            rw [hd i (by omega) hib, ih (i - 2) (by omega) (by omega)]
          _ = g i := sub_add_cancel _ _
  intro i hi
  exact aux (b + 1) i (by omega) hi

/-- Exact coefficient reconstruction at all degrees, including b = 0. -/
theorem reconstruct (b : ℕ) (P : ℕ → R) (L : ℤ → R)
    (hneg : ∀ i, i < 0 → L i = 0)
    (hs : Mirror (2 * (b : ℤ)) L)
    (hP : ∀ i : ℕ, i ≤ b → stepSub (stepSub L) (i : ℤ) = P i) :
    L = rebuild b P := by
  have h0 : ∀ i, i < 0 → L i = rebuild b P i := by
    intro i hi
    rw [hneg i hi, rebuildVanish b P i hi]
  have h1 : ∀ i, i < 0 → stepSub L i = stepSub (rebuild b P) i := by
    intro i hi
    unfold stepSub
    rw [h0 i hi, h0 (i - 2) (by omega)]
  have h2 : ∀ i : ℤ, 0 ≤ i → i ≤ (b : ℤ) →
      stepSub (stepSub L) i = stepSub (stepSub (rebuild b P)) i := by
    intro i hi hib
    have hj : i.toNat ≤ b := by omega
    have h := (hP i.toNat hj).trans (rebuildTriangle b P i.toNat hj).symm
    rw [Int.toNat_of_nonneg hi] at h
    exact h
  have hd := recoverLow (b := b) h1 h2
  have he := recoverLow (b := b) h0 (fun i _ hib => hd i hib)
  funext i
  by_cases hi : i ≤ (b : ℤ)
  · exact he i hi
  · exact (hs i).symm.trans
      ((he (2 * (b : ℤ) - i) (by omega)).trans (rebuildMirror b P i))

#print axioms kernelTriangle
#print axioms rebuildTriangle
#print axioms reconstruct

end Wang.ReciprocalRebuild
