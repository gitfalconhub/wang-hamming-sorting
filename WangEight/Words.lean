import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-! Binary words, alternating complementation, and the three parts of a Hamming
ball decomposition. The unrestricted finite counts include both words of each
antipodal pair and use the original linear change count. -/

namespace WangEight.Words
open Finset

abbrev Word (n : ℕ) := Fin n → Fin 2

def jumps : {n : ℕ} → Word n → ℕ
  | 0, _ => 0
  | m+1, x => (univ.filter (fun i : Fin m => x i.castSucc ≠ x i.succ)).card

def volume (n k d : ℕ) (y : Word n) : ℕ :=
  (univ.filter fun x : Word n => jumps x ≤ k ∧ hammingDist x y ≤ d).card

def middle {n : ℕ} (d : ℕ) (y : Word n) : ℕ :=
  (univ.filter fun x : Word n =>
    jumps x ≤ 6 ∧ d < hammingDist x y ∧ hammingDist x y + d < n).card

def ones (n : ℕ) : Word n := fun _ => 1

def mapBits {n : ℕ} (s : Fin n → Bool) (x : Word n) : Word n :=
  fun i => if s i then 1-x i else x i

def toggle {n : ℕ} (x : Word n) : Word n := mapBits (fun i => decide (i.val % 2 = 1)) x
def opposite {n : ℕ} (x : Word n) : Word n := mapBits (fun _ => true) x
def alternating (n : ℕ) : Word n := toggle (ones n)

theorem mapBits_involutive {n} (s : Fin n → Bool) : Function.Involutive (mapBits s) := by
  intro x
  funext i
  cases h : s i <;> simp [mapBits, h]

theorem mapBits_dist {n} (s : Fin n → Bool) (x y : Word n) :
    hammingDist (mapBits s x) (mapBits s y) = hammingDist x y := by
  apply hammingDist_comp (fun i a => if s i then 1-a else a)
  intro i a b
  cases s i <;> simp

private theorem unequal_opposite (a b : Fin 2) : (1-a ≠ b) ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide

theorem toggle_jumps {n} (x : Word n) : jumps (toggle x) + jumps x = n-1 := by
  cases n with
  | zero => rfl
  | succ m =>
    have h (i : Fin m) : toggle x i.castSucc ≠ toggle x i.succ ↔ ¬x i.castSucc ≠ x i.succ := by
      by_cases h : i.val % 2 = 1
      · have hs : (i.val+1) % 2 ≠ 1 := by omega
        simpa [toggle, mapBits, h, hs] using unequal_opposite (x i.castSucc) (x i.succ)
      · have hs : (i.val+1) % 2 = 1 := by omega
        simpa [toggle, mapBits, h, hs, eq_comm, ne_comm] using unequal_opposite (x i.succ) (x i.castSucc)
    simp only [jumps, h]
    simpa [add_comm] using card_filter_add_card_filter_not
      (s := (univ : Finset (Fin m))) (fun i => x i.castSucc ≠ x i.succ)

theorem opposite_jumps {n} (x : Word n) : jumps (opposite x) = jumps x := by
  cases n with
  | zero => rfl
  | succ m => simp [jumps, opposite, mapBits]

theorem opposite_dist {n} (x y : Word n) : hammingDist x y + hammingDist (opposite x) y = n := by
  have h (i : Fin n) : opposite x i ≠ y i ↔ ¬x i ≠ y i := by
    simpa [opposite, mapBits] using unequal_opposite (x i) (y i)
  unfold hammingDist
  simp only [h]
  simpa using card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (fun i => x i ≠ y i)

private theorem count_involution {α : Type*} [Fintype α] [DecidableEq α]
    (e : α → α) (he : Function.Involutive e)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x ↔ Q (e x)) :
    (univ.filter P).card = (univ.filter Q).card := by
  have eq : (univ.filter P).image e = univ.filter Q := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _, (h y).mp (mem_filter.mp hy).2⟩
    · intro hx
      exact mem_image.mpr ⟨e x, mem_filter.mpr ⟨mem_univ _,
        (h (e x)).mpr (by simpa only [he x] using (mem_filter.mp hx).2)⟩, he x⟩
  rw [←eq, card_image_of_injective _ he.injective]

def ball {n} (d : ℕ) (y : Word n) : ℕ :=
  (univ.filter fun x : Word n => hammingDist x y ≤ d).card

theorem ball_eq {n} (d : ℕ) (y z : Word n) : ball d y = ball d z := by
  let s : Fin n → Bool := fun i => decide (y i ≠ z i)
  have sends : mapBits s y = z := by
    funext i
    unfold mapBits s
    generalize y i = a
    generalize z i = b
    fin_cases a <;> fin_cases b <;> decide
  apply count_involution (mapBits s) (mapBits_involutive s)
  intro x
  rw [← sends, mapBits_dist]

theorem volume_add_transformed {n} (hn : 8 ≤ n) (d : ℕ) (y : Word n) :
    volume n (n-8) d y + volume n 6 d (toggle y) = ball d y := by
  let F := univ.filter fun x : Word n => hammingDist x y ≤ d
  have part := card_filter_add_card_filter_not (s := F) (fun x => jumps x ≤ n-8)
  have adm : F.filter (fun x => jumps x ≤ n-8) =
      univ.filter fun x : Word n => jumps x ≤ n-8 ∧ hammingDist x y ≤ d := by
    ext; simp [F, and_comm]
  have rest : F.filter (fun x => ¬ jumps x ≤ n-8) =
      univ.filter fun x : Word n => ¬jumps x ≤ n-8 ∧ hammingDist x y ≤ d := by
    ext; simp [F, and_comm]
  rw [adm,rest] at part
  have tr := count_involution (toggle (n:=n)) (mapBits_involutive _)
    (fun x => ¬jumps x ≤ n-8 ∧ hammingDist x y ≤ d)
    (fun x => jumps x ≤ 6 ∧ hammingDist x (toggle y) ≤ d) (by
      intro x
      have hj := toggle_jumps x
      have hd := mapBits_dist (fun i : Fin n => decide (i.val % 2 = 1)) x y
      change hammingDist (toggle x) (toggle y) = hammingDist x y at hd
      rw [hd]
      omega)
  exact (by simpa only [volume, ball, ←tr] using part)

theorem twice_low_volume_add_middle {n} (d : ℕ) (hd : 2*d < n) (y : Word n) :
    2*volume n 6 d y + middle d y = (univ.filter (fun x : Word n => jumps x ≤ 6)).card := by
  let F := univ.filter (fun x : Word n => jumps x ≤ 6)
  let A := F.filter (fun x => hammingDist x y ≤ d)
  let B := F.filter (fun x => ¬hammingDist x y ≤ d)
  have total := card_filter_add_card_filter_not (s:=F) (fun x => hammingDist x y ≤ d)
  change A.card + B.card = F.card at total
  have tail := card_filter_add_card_filter_not (s:=B) (fun x => hammingDist x y + d < n)
  have near : A.card = volume n 6 d y := by simp [A,F,volume,filter_filter]
  have mid : (B.filter (fun x => hammingDist x y + d < n)).card = middle d y := by
    unfold middle; congr 1; ext x
    simp [B,F]; omega
  have far : B.filter (fun x => ¬hammingDist x y + d < n) =
      univ.filter (fun x : Word n => jumps x ≤ 6 ∧ n ≤ hammingDist x y + d) := by
    ext x; simp [B,F]; omega
  have opp := count_involution (opposite (n:=n)) (mapBits_involutive _)
    (fun x => jumps x ≤ 6 ∧ hammingDist x y ≤ d)
    (fun x => jumps x ≤ 6 ∧ n ≤ hammingDist x y + d) (by
      intro x; rw [opposite_jumps]; have := opposite_dist x y; omega)
  rw [mid,far,←opp] at tail
  change middle d y + volume n 6 d y = B.card at tail
  change _ = F.card
  omega

theorem volume_le_iff_middle_le {n d : ℕ} (hn : 8 ≤ n) (hd : 2*d < n) (y z : Word n) :
    volume n (n-8) d y ≤ volume n (n-8) d z ↔ middle d (toggle y) ≤ middle d (toggle z) := by
  have h₁ := volume_add_transformed hn d y
  have h₂ := volume_add_transformed hn d z
  have h₃ := twice_low_volume_add_middle d hd (toggle y)
  have h₄ := twice_low_volume_add_middle d hd (toggle z)
  have h₅ := ball_eq d y z
  omega

end WangEight.Words
