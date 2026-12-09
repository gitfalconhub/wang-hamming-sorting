import WangSorting.LongRun
import WangSorting.AnchoredShell
import WangSorting.Variation

namespace WangSorting.DynamicSlope

open LongRun Flips Extensions WangEight.Words
open Finset

private theorem vol_cast {n m k d : Nat} (h : n=m) (x : Word n) (y : Word m)
    (he : ∀ i : Fin m, x (Fin.cast h.symm i) = y i) :
    WangEight.Original.volume n k d x = WangEight.Original.volume m k d y := by
  subst m
  have : x=y := funext he
  rw [this]

theorem value_append (B : List Bool) (c : Bool) (k d : Nat) :
    value (B++[c]) k d = (WangEight.Original.volume (B.length+1) k d
      (extend (asWord B) (if c then 1 else 0)) : ℤ) := by
  unfold value
  congr 1
  apply vol_cast (by simp)
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [asWord,Fin.cast]
  · simp [asWord,Fin.cast,List.getElem_append_left j.isLt]

private theorem no_gain_at_zero {n : Nat} (y : Word (n+1)) (c : Fin 2) (k : Nat) :
    WangEight.Original.volume (n+2) k 0 (extend y c) ≤
    WangEight.Original.volume (n+1) k 0 y := by
  rw [volume_sum,sum_extend,volume_sum]
  apply sum_le_sum
  intro x _
  simp only [Fin.sum_univ_two, jumps_extend,dist_extend]
  by_cases hxy : x=y
  · subst y
    generalize x (Fin.last n) = t
    fin_cases c <;> fin_cases t <;> norm_num <;> split_ifs <;> omega
  · generalize x (Fin.last n) = t
    fin_cases c <;> fin_cases t <;> simp [hxy]

private theorem append_zero_le (B : List Bool) (c : Bool) (hn : 0<B.length) :
    value (B++[c]) 4 0 ≤ value B 4 0 := by
  rw [value_append]
  unfold value
  suffices h : ∀ {n} (y : Word n), 0<n → ∀ b : Fin 2,
      WangEight.Original.volume (n+1) 4 0 (extend y b) ≤ WangEight.Original.volume n 4 0 y by
    exact_mod_cast h (asWord B) hn _
  intro n y hn b
  cases n with
  | zero => omega
  | succ n => exact no_gain_at_zero y b 4

/-- Above the cutoff-three variation threshold the ordinary volume cannot grow
under a single appended bit at cutoff four. -/
theorem append_le_of_many_jumps (B : List Bool) (c : Bool) (s : Nat) (hn : 0<B.length)
    (hj : 3+2*s < WangEight.Original.jumps (asWord B)) :
    value (B++[c]) 4 (s+1) ≤ value B 4 (s+1) := by
  rw [value_append]
  unfold value
  have van := volume_zero_of_many_changes (asWord B) (k:=3) (d:=s) hj
  suffices hh : ∀ {n} (y : Word n), 0<n → WangEight.Original.volume n 3 s y=0 →
      ∀ b : Fin 2, WangEight.Original.volume (n+1) 4 (s+1) (extend y b) ≤
      WangEight.Original.volume n 4 (s+1) y by
    exact_mod_cast hh (asWord B) hn van _
  intro n y hn h b
  cases n with
  | zero => omega
  | succ n =>
    have eqn := one_bit_anchored_shell y b 3 s
    rw [h] at eqn
    norm_num1 at eqn
    omega

/-- Lengthening a block containing more than d copies cannot reduce the ordinary
cutoff-four ball volume. -/
theorem value_monotone_long (u v : List Bool) (c : Bool) (L d : Nat) (hle : d+1≤L) :
    value (insertRun u v c L) 4 d ≤ value (insertRun u v c (L+1)) 4 d := by
  induction d generalizing L with
  | zero =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
    exact (value_at_zero u v c j 4 (by decide)).ge
  | succ d ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
    have eqn := value_step u v c j 2 d (by decide) (by simp [insertRun]; omega)
    dsimp only at eqn
    norm_num1 at eqn
    change value (insertRun u v c (j+1)) 4 (d+1) ≤ value (insertRun u v c (j+2)) 4 (d+1)
    have prev := ih j (by omega)
    have val : 0 ≤ value (insertRun u v c j) 2 d := by unfold value; positivity
    omega

private theorem sorted_append (B : List Bool) (c : Bool) (d : Nat) (hw : d+1≤ B.count c) :
    value (sortedWord B) 4 d ≤ value (sortedWord (B++[c])) 4 d := by
  cases c with
  | false =>
    simpa [sortedWord,insertRun] using
      value_monotone_long (List.replicate (B.count true) true) [] false (B.count false) d hw
  | true =>
    simpa [sortedWord,insertRun] using
      value_monotone_long [] (List.replicate (B.count false) false) true (B.count true) d hw

theorem singleton (B : List Bool) (c : Bool) (s : Nat) (hn : 0<B.length)
    (hw : s+1≤B.count c) (hj : 2*s+1 < WangEight.Original.jumps (asWord B)) :
    gap B 4 s ≤ gap (B++[c]) 4 s := by
  have hs := sorted_append B c s hw
  have hu : value (B++[c]) 4 s ≤ value B 4 s := by
    cases s with
    | zero => exact append_zero_le B c hn
    | succ s => exact append_le_of_many_jumps B c s hn (by omega)
  unfold gap
  omega

/-- The run extension is safe above the residual variation threshold, stated in
the actual linear changes of the residual word and its count of the chosen bit. -/
theorem strict_dynamic (B : List Bool) (c : Bool) (L d : Nat) (hn : 0<B.length)
    (_hL : 0<L) (hp : 2*d < B.length+L) (hw : d+1≤L+B.count c)
    (hj : 2*d+1 < 2*L + WangEight.Original.jumps (asWord B)) :
    gap (B++List.replicate L c) 4 d ≤ gap (B++List.replicate (L+1) c) 4 d := by
  suffices h : ∀ d L : Nat, 2*d < B.length+L → d+1≤L+B.count c →
      2*d+1 < 2*L + WangEight.Original.jumps (asWord B) →
      gap (insertRun B [] c L) 4 d ≤ gap (insertRun B [] c (L+1)) 4 d by
    simpa [insertRun] using h d L hp hw hj
  intro d
  induction d with
  | zero =>
    intro l _ hw hj
    cases l with
    | zero => simpa [insertRun] using singleton B c 0 hn (by omega) (by omega)
    | succ l => exact (gap_at_zero B [] c l).ge
  | succ d ih =>
    intro l hprop hw hj
    cases l with
    | zero => simpa [insertRun] using singleton B c (d+1) hn (by omega) (by omega)
    | succ l =>
      have hrec := gap_step_all B [] c l 2 d (by decide)
      dsimp only at hrec
      norm_num1 at hrec
      change gap (insertRun B [] c (l+1)) 4 (d+1) ≤ gap (insertRun B [] c (l+2)) 4 (d+1)
      have prev := ih l (by omega) (by omega) (by omega)
      have low : 0 ≤ gap (insertRun B [] c l) 2 d := by
        unfold gap value
        exact sub_nonneg.mpr (by exact_mod_cast sorted_volume_two_list _ d (by simp [insertRun]; omega))
      omega

end WangSorting.DynamicSlope
