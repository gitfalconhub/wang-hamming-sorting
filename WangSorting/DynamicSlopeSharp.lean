import WangSorting.DynamicSlopeSorted
import WangSorting.DynamicSlopeAlternating

namespace WangSorting.DynamicSlope

open Finset WangEight.Words LongRun

private theorem volume_zero_one (xs : List Bool) (k : Nat) : value xs k 0 ≤ 1 := by
  have h : (univ.filter (fun x : Word xs.length =>
      WangEight.Original.jumps x ≤ k ∧ hammingDist x (asWord xs) ≤ 0)) ⊆ {asWord xs} := by
    intro x hx
    simpa using (mem_filter.mp hx).2.2
  unfold value WangEight.Original.volume
  exact_mod_cast (card_le_card h).trans_eq (card_singleton _)

/-- Sparse cutoff-three bound for an arbitrary positive-length center at the
first radius which can reach an admissible word. -/
theorem sparse_squares (B : List Bool) (r : Nat)
    (hj : WangEight.Original.jumps (asWord B) = 2*(r+1)) :
    value B 3 r ≤ ∑ i ∈ range (r+1), ((i:ℤ)+1)^2 := by
  cases r with
  | zero => simpa using volume_zero_one B 3
  | succ r =>
    obtain ⟨b,h⟩ := compress_sparse B r hj
    exact h.trans_eq (alternating_squares b (r+1))

private theorem gain_upper (B : List Bool) (c : Bool) (r : Nat) (hn : 0<B.length) :
    value (B++[c]) 4 (r+1)-value B 4 (r+1) ≤ value B 3 r := by
  rw [value_append]
  unfold value
  suffices h : ∀ {n} (y : Word n), 0<n → ∀ a : Fin 2,
      (WangEight.Original.volume (n+1) 4 (r+1) (Extensions.extend y a):ℤ) -
      WangEight.Original.volume n 4 (r+1) y ≤ WangEight.Original.volume n 3 r y by
    exact h (asWord B) hn _
  intro n y hp a
  cases n with
  | zero => omega
  | succ n =>
    have eq := Extensions.one_bit_anchored_shell y a 3 r
    change WangEight.Original.volume (n+2) 4 (r+1) (Extensions.extend y a) +
      Extensions.anchoredShell y a 4 (r+1) = WangEight.Original.volume (n+1) 4 (r+1) y +
      WangEight.Original.volume (n+1) 3 r y at eq
    change (WangEight.Original.volume (n+2) 4 (r+1) (Extensions.extend y a):ℤ) -
      WangEight.Original.volume (n+1) 4 (r+1) y ≤ WangEight.Original.volume (n+1) 3 r y
    omega

theorem singleton_critical (B : List Bool) (c : Bool) (a : Nat) (hn : 0<B.length)
    (ha : 0<a) (hw : a≤B.count c) (hz : a<B.count (!c))
    (hj : WangEight.Original.jumps (asWord B)=2*a) :
    gap B 4 a ≤ gap (B++[c]) 4 a := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  have lower := sorted_increment B c (r+1) hw hz
  have upper := (gain_upper B c r hn).trans (sparse_squares B r hj)
  change gap B 4 (r+1) ≤ gap (B++[c]) 4 (r+1)
  unfold gap
  omega

/-- Extending a particular block of color c cannot decrease the cutoff-four
sorting gap once L+a≥d, where the residual word B has 2a linear changes.
The two population bounds express the run profile's elementary color counts. -/
theorem sharp_dynamic (B : List Bool) (c : Bool) (L d a : Nat) (hn : 0<B.length)
    (ha : 0<a) (hp : 2*d < B.length+L) (hw : a≤B.count c) (hz : a<B.count (!c))
    (hj : WangEight.Original.jumps (asWord B)=2*a) (hcap : d≤L+a) :
    gap (B++List.replicate L c) 4 d ≤ gap (B++List.replicate (L+1) c) 4 d := by
  have base (d : Nat) (hd : d≤a) : gap B 4 d ≤ gap (B++[c]) 4 d := by
    rcases eq_or_lt_of_le hd with rfl | h
    · exact singleton_critical B c d hn ha hw hz hj
    · exact singleton B c d hn (by omega) (by omega)
  suffices h : ∀ d L, 2*d < B.length+L → d≤L+a →
      gap (insertRun B [] c L) 4 d ≤ gap (insertRun B [] c (L+1)) 4 d by
    simpa [insertRun] using h d L hp hcap
  intro d
  induction d with
  | zero =>
    intro l _ _
    cases l with
    | zero => simpa [insertRun] using base 0 (by omega)
    | succ l => exact (gap_at_zero B [] c l).ge
  | succ d ih =>
    intro l hp hc
    cases l with
    | zero => simpa [insertRun] using base (d+1) (by omega)
    | succ l =>
      have eq := gap_step_all B [] c l 2 d (by decide)
      dsimp only at eq
      norm_num1 at eq
      have prev := ih l (by omega) (by omega)
      have low := RunReduction.cutoff_two_gap_nonnegative (insertRun B [] c l) d (by simp [insertRun]; omega)
      change gap (insertRun B [] c (l+1)) 4 (d+1) ≤ gap (insertRun B [] c (l+2)) 4 (d+1)
      omega

end WangSorting.DynamicSlope
