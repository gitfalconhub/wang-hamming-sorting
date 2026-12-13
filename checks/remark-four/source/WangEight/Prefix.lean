import WangEight.Correlation
import WangEight.Endpoints

namespace WangEight.Prefix
open WangEight.Words
open WangEight.Cuts
open Finset

/-- Doubled heights at the beginnings of all positions, including the seam. -/
def heights : List ℤ → ℤ → List ℤ
  | [], _ => []
  | a :: l, p => (2*p) :: heights l (p+a)

/-- Undoubled heights at the marked positions, in their original order. -/
def marked : List (Bool × ℤ) → ℤ → List ℤ
  | [], _ => []
  | (flag,a)::l, p => if flag then p :: marked l (p+a) else marked l (p+a)

def reverseAlt (l : List ℤ) (q : ℤ) : ℤ := l.foldl (fun r x => x-r) q

theorem scan_fold (l : List (Bool × ℤ)) (p q : ℤ) :
    l.foldl scanStep (p,q) =
      (p + (l.map Prod.snd).sum, reverseAlt (marked l p) q) := by
  induction l generalizing p q with
  | nil => simp [marked, reverseAlt]
  | cons a l ih =>
    rcases a with ⟨flag,a⟩
    cases flag <;> simp [marked, scanStep, reverseAlt, ih, add_assoc]

theorem directed (l : List ℤ) (p q z : ℤ) :
    WangEight.Endpoints.accumulate (l.map (fun a => 2*a)) p (z-2*p*q) =
    z - 2 * (if l.length % 2 = 0 then p else -p) * reverseAlt l q := by
  induction l generalizing p q z with
  | nil => simp [WangEight.Endpoints.accumulate, reverseAlt]
  | cons a l ih =>
    simp only [List.map_cons, WangEight.Endpoints.accumulate, List.length_cons]
    rw [show z - 2*p*q+p*(2*a) = z-2*(-p)*(a-q) by ring, ih]
    change _ = z - 2 * _ * reverseAlt l (a-q)
    by_cases hp : l.length % 2 = 0
    · rw [if_pos hp, if_neg (by omega)]
    · rw [if_neg hp, if_pos (by omega), neg_neg]

private theorem cons_sum {n} (f : (Fin (n+1) → Bool) → ℕ) :
    ∑ c, f c = (∑ c : Fin n → Bool, f (Fin.cons false c)) +
               (∑ c : Fin n → Bool, f (Fin.cons true c)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) f,
    Fintype.sum_prod_type, Fintype.sum_bool]
  exact Nat.add_comm _ _

/-- Counting all binary choices of boundary positions agrees with the recursive
endpoint scan, also when two positions have the same height. -/
theorem masks_sum {n : ℕ} (t : Fin n → ℤ) (test : ℕ → ℤ → ℕ) (p : ℤ) (u : ℕ) (s z : ℤ) :
    (∑ c : Fin n → Bool,
      let l := marked (List.ofFn fun i => (c i,t i)) p
      test (u + l.length) (WangEight.Endpoints.accumulate (l.map (fun a => 2*a)) s z)) =
    WangEight.Endpoints.scan test (heights (List.ofFn t) p) u s z := by
  induction n generalizing p u s z with
  | zero => simp [heights, marked, WangEight.Endpoints.scan, WangEight.Endpoints.accumulate]
  | succ n ih =>
    rw [cons_sum]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, marked, Bool.false_eq_true,
      if_true, if_false, heights, List.map_cons, List.length_cons,
      WangEight.Endpoints.accumulate, WangEight.Endpoints.scan]
    rw [ih]
    congr 1
    rw [← ih]
    apply sum_congr rfl
    intro c _
    congr 1; omega

end WangEight.Prefix
