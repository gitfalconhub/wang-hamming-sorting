import Mathlib.Tactic

/-! Encoding a binary word by its initial bit and its cyclic change boundaries. -/
namespace WangEight.Cuts

open Finset

def changes {n : ℕ} (x : Fin (n+1) → Fin 2) : Finset (Fin n) :=
  univ.filter fun i => x i.castSucc ≠ x i.succ

def decode {n : ℕ} (b : Fin 2) (s : Finset (Fin n)) : Fin (n+1) → Fin 2 :=
  Fin.induction b (fun i prev => if i ∈ s then 1 - prev else prev)

@[simp] theorem decode_zero {n : ℕ} (b : Fin 2) (s : Finset (Fin n)) :
    decode b s 0 = b := rfl

@[simp] theorem decode_step {n : ℕ} (b : Fin 2) (s : Finset (Fin n)) (i : Fin n) :
    decode b s i.succ = (if i ∈ s then 1 - decode b s i.castSucc else decode b s i.castSucc) := by
  simp [decode, Fin.induction_succ]

private theorem flip_ne (b : Fin 2) : b ≠ 1-b := by fin_cases b <;> decide

private theorem other_eq (a b : Fin 2) (h : a ≠ b) : 1-a=b := by
  fin_cases a <;> fin_cases b <;> first | rfl | contradiction

@[simp] theorem changes_decode {n : ℕ} (b : Fin 2) (s : Finset (Fin n)) :
    changes (decode b s) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [changes, decode_step, h, flip_ne]

@[simp] theorem decode_changes {n : ℕ} (x : Fin (n+1) → Fin 2) :
    decode (x 0) (changes x) = x := by
  funext i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [decode_step, ih]
    by_cases h : x i.castSucc = x i.succ
    · simp [changes, h]
    · simp [changes, h, other_eq _ _ h]

def wordEquiv (n : ℕ) : (Fin (n+1) → Fin 2) ≃ Fin 2 × Finset (Fin n) where
  toFun x := (x 0, changes x)
  invFun p := decode p.1 p.2
  left_inv := decode_changes
  right_inv p := by simp

def addSeam {n : ℕ} (s : Finset (Fin n)) : Finset (Fin (n+1)) :=
  if s.card % 2 = 0 then s.map (Fin.succEmb n) else insert 0 (s.map (Fin.succEmb n))

def stripSeam {n : ℕ} (c : Finset (Fin (n+1))) : Finset (Fin n) :=
  univ.filter fun i => i.succ ∈ c

private theorem zero_absent {n : ℕ} (s : Finset (Fin n)) : 0 ∉ s.map (Fin.succEmb n) := by simp

@[simp] theorem seam_succ {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    i.succ ∈ addSeam s ↔ i ∈ s := by
  unfold addSeam
  split <;> simp

@[simp] theorem strip_add {n : ℕ} (s : Finset (Fin n)) : stripSeam (addSeam s) = s := by
  ext i
  simp [stripSeam]

theorem card_addSeam {n : ℕ} (s : Finset (Fin n)) :
    (addSeam s).card = s.card + s.card % 2 := by
  unfold addSeam
  split <;> simp_all

theorem seam_even {n : ℕ} (s : Finset (Fin n)) : (addSeam s).card % 2 = 0 := by
  rw [card_addSeam]; omega

theorem seam_six {n : ℕ} (s : Finset (Fin n)) : (addSeam s).card ≤ 6 ↔ s.card ≤ 6 := by
  rw [card_addSeam]; omega

private theorem stripped_map {n : ℕ} (c : Finset (Fin (n+1))) :
    (stripSeam c).map (Fin.succEmb n) = c.erase 0 := by
  ext i
  induction i using Fin.cases with
  | zero => simp
  | succ i => simp [stripSeam]

theorem add_strip {n : ℕ} (c : Finset (Fin (n+1))) (even : c.card % 2 = 0) :
    addSeam (stripSeam c) = c := by
  have hc : (stripSeam c).card = (c.erase 0).card := by
    rw [← stripped_map, card_map]
  unfold addSeam
  rw [hc, stripped_map]
  by_cases hz : 0 ∈ c
  · have he := card_erase_add_one hz
    rw [if_neg (by omega), insert_erase hz]
  · simp [erase_eq_of_notMem hz, even]

def evenCutEquiv (n : ℕ) : Finset (Fin n) ≃ {c : Finset (Fin (n+1)) // c.card % 2 = 0} where
  toFun s := ⟨addSeam s, seam_even s⟩
  invFun c := stripSeam c.1
  left_inv := strip_add
  right_inv c := Subtype.ext (add_strip _ c.2)

end WangEight.Cuts
