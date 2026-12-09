import WangEight.MiddleCuts

namespace WangEight.Cuts

open Finset WangEight.Words

def spin (a : Fin 2) : ℤ := if a = 1 then 1 else -1

def corr {n : ℕ} (x y : Word n) : ℤ := ∑ i, spin (x i) * spin (y i)

theorem corr_eq_distance {n : ℕ} (x y : Word n) :
    corr x y = (n : ℤ) - 2 * hammingDist x y := by
  have term (a b : Fin 2) :
      spin a * spin b = 1 - 2 * (if a ≠ b then (1:ℤ) else 0) := by
    fin_cases a <;> fin_cases b <;> decide
  simp only [corr, term, sum_sub_distrib, ← mul_sum]
  rw [Finset.sum_boole]
  simp [hammingDist]

def scanStep (st : ℤ × ℤ) (item : Bool × ℤ) : ℤ × ℤ :=
  (st.1 + item.2, if item.1 then st.1 - st.2 else st.2)

def scan {n : ℕ} (c : Fin n → Bool) (y : Word n) : ℤ × ℤ :=
  (List.ofFn (fun i => (c i, spin (y i)))).foldl scanStep (0,0)

private theorem scan_snoc {n} (c : Fin (n+1) → Bool) (y : Word (n+1)) :
    scan c y = scanStep (scan (fun i => c i.castSucc) (fun i => y i.castSucc))
      (c (Fin.last n), spin (y (Fin.last n))) := by
  unfold scan
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  rfl

/-- The selected cuts flip the running direction exactly when the word changes.
The cut at zero has prefix height zero and can have either value. -/
theorem corr_scan {n} (x y : Word (n+1)) (c : Fin (n+1) → Bool)
    (hc : ∀ i : Fin n, c i.succ = decide (x i.castSucc ≠ x i.succ)) :
    (scan c y).1 - 2*(scan c y).2 = spin (x (Fin.last n)) * corr x y := by
  induction n with
  | zero =>
    rw [scan_snoc]
    simp [scan, scanStep, corr]
    generalize x 0 = a
    fin_cases a <;> simp [spin]
  | succ n ih =>
    let x' : Word (n+1) := fun i => x i.castSucc
    let y' : Word (n+1) := fun i => y i.castSucc
    let c' : Fin (n+1) → Bool := fun i => c i.castSucc
    have prev := ih x' y' c' (fun i => hc i.castSucc)
    have next := hc (Fin.last n)
    have corrstep : corr x y = corr x' y' +
        spin (x (Fin.last (n+1))) * spin (y (Fin.last (n+1))) := Fin.sum_univ_castSucc _
    have sq (v : Fin 2) : spin v * spin v = 1 := by fin_cases v <;> decide
    have diff (v w : Fin 2) (hn : v ≠ w) : spin w = -spin v := by
      fin_cases v <;> fin_cases w <;> first | decide | contradiction
    have lastEq : (Fin.last n).succ = Fin.last (n+1) := rfl
    rw [lastEq] at next
    rw [scan_snoc, corrstep]
    change (scan c' y').1 + _ - 2*(if c (Fin.last (n+1)) then (scan c' y').1 - (scan c' y').2 else (scan c' y').2) = _
    rw [next]
    by_cases h : x ((Fin.last n).castSucc) = x (Fin.last (n+1))
    · have same : spin (x (Fin.last (n+1))) = spin (x' (Fin.last n)) := congrArg spin h.symm
      simp only [h, ne_self_iff_false, decide_false, Bool.false_eq_true, if_false, same]
      linear_combination prev - spin (y (Fin.last (n+1))) * (sq (x' (Fin.last n)))
    · have opp : spin (x (Fin.last (n+1))) = -spin (x' (Fin.last n)) := diff _ _ h
      rw [if_pos (decide_eq_true h), opp]
      linear_combination -prev - spin (y (Fin.last (n+1))) * (sq (x' (Fin.last n)))

end WangEight.Cuts
