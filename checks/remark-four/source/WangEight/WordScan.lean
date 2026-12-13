import WangEight.Prefix

namespace WangEight.Prefix
open Finset WangEight.Words WangEight.Cuts
open WangEight.Endpoints (accept accumulate)

def spins {n} (y : Word n) : List ℤ := List.ofFn fun i => spin (y i)
def total {n} (y : Word n) : ℤ := ∑ i, spin (y i)

def flags (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun s i := decide (i ∈ s)
  invFun c := univ.filter fun i => c i = true
  left_inv s := by ext; simp
  right_inv c := by funext i; simp

def items {n} (y : Word n) (c : Fin n → Bool) : List (Bool × ℤ) :=
  List.ofFn fun i => (c i,spin (y i))

private theorem marked_length (l : List (Bool × ℤ)) (p : ℤ) :
    (marked l p).length = (l.map (fun x => if x.1 then (1:ℕ) else 0)).sum := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => rcases a with ⟨b,v⟩; cases b <;> simp [marked, ih, Nat.add_comm]

theorem marked_card {n} (c : Finset (Fin n)) (y : Word n) :
    (marked (items y (flags n c)) 0).length = c.card := by
  rw [marked_length]
  simp only [items, flags, Equiv.coe_fn_mk, ← List.ofFn_comp', List.sum_ofFn,
    decide_eq_true_eq]
  simp

private theorem pieces {n} (y : Word n) (c : Fin n → Bool) :
    scan c y = (total y, reverseAlt (marked (items y c) 0) 0) := by
  rw [scan, scan_fold]
  simp only [items, total, zero_add, ← List.ofFn_comp', List.sum_ofFn]

theorem score_indicator {n d : ℕ} (hd : 2*d+2 ≤ n+1)
    (c : Finset (Fin (n+1))) (y : Word (n+1)) :
    (if c ∈ goodCuts d y then 1 else 0) =
       let l := marked (items y (flags (n+1) c)) 0
       accept (n+1-2*d-2) l.length
          (accumulate (l.map (fun a => 2*a)) (-1) (-total y)) := by
  dsimp only
  let x := decode 0 (stripSeam c)
  let bits := flags (n+1) c
  let l := marked (items y bits) 0
  have hlen : l.length = c.card := marked_card c y
  have hx (i : Fin n) : bits i.succ = decide (x i.castSucc ≠ x i.succ) := by
    have eq : changes x = stripSeam c := changes_decode 0 _
    have h1 : i ∈ changes x ↔ x i.castSucc ≠ x i.succ := by
      simp only [changes, mem_filter, mem_univ, true_and]
    have h2 : i ∈ stripSeam c ↔ i.succ ∈ c := by simp [stripSeam]
    rw [eq] at h1
    have he := h2.symm.trans h1
    change decide (i.succ ∈ c) = decide (x i.castSucc ≠ x i.succ)
    by_cases h : i.succ ∈ c
    · simp [h, he.mp h]
    · simp [h, mt he.mpr h]
  change _ = accept _ l.length (accumulate (l.map _) (-1) (-total y))
  by_cases hc : c.card % 2 = 0
  · have corrval := corr_scan x y bits hx
    rw [pieces] at corrval
    change total y - 2 * reverseAlt l 0 = spin (x (Fin.last n)) * corr x y at corrval
    have dr := directed l (-1) 0 (-total y)
    have he : l.length % 2 = 0 := hlen ▸ hc
    simp only [mul_zero, sub_zero, if_pos he] at dr
    rw [dr, accept, hlen]
    have hs : |spin (x (Fin.last n))| = 1 := by unfold spin; split <;> decide
    have hz : |-total y - 2 * (-1) * reverseAlt l 0| = |corr x y| := by
      rw [show -total y - 2 * (-1) * reverseAlt l 0 = -(total y - 2 * reverseAlt l 0) by ring,
        abs_neg, corrval, abs_mul, hs, one_mul]
    rw [hz, corr_eq_distance]
    have test : inBand d x y ↔ |(n+1 : ℕ) - 2*(hammingDist x y : ℤ)| ≤ ((n+1-2*d-2 : ℕ) : ℤ) := by
      unfold inBand
      rw [abs_le]
      omega
    simp only [goodCuts, mem_filter, mem_univ, true_and, hc, Nat.cast_add, Nat.cast_one] at *
    simp only [← test]
    rfl
  · simp [goodCuts, accept, hlen, hc]

theorem middle_eq_scan {n d : ℕ} (hd : 2*d+2 ≤ n+1) (y : Word (n+1)) :
    middle d y = 2 * WangEight.Endpoints.scan (accept (n+1-2*d-2)) (heights (spins y) 0) 0 (-1) (-total y) := by
  rw [middle_eq_twice_goodCuts]
  congr 1
  unfold spins
  rw [← masks_sum (t := (fun i => spin (y i)))]
  rw [← Equiv.sum_comp (flags (n+1))]
  calc
    _ = ∑ c : Finset (Fin (n+1)), if c ∈ goodCuts d y then (1:ℕ) else 0 := by simp
    _ = _ := by
      apply sum_congr rfl
      intro c _
      simpa only [Nat.zero_add, items] using score_indicator hd c y

end WangEight.Prefix
