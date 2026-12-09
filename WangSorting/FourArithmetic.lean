import Mathlib.Tactic

namespace WangSorting.Flips

private theorem choose_two_add (a b : Nat) :
    (a+b).choose 2 = a.choose 2 + b*a + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Nat.choose_succ_succ, ih, Nat.choose_succ_succ, Nat.succ_mul]
    simp only [Nat.choose_one_right,show Nat.succ 1 = 2 from rfl]
    omega

/-- Four marked edges. T counts unordered pairs touching a high-degree site. -/
theorem four_numeric (n s B T : Nat) (hn : 10 ≤ n) (hs : s ≤ 4)
    (hb : B+2*s=8) (ht : T+(n-s).choose 2=n.choose 2) :
    1+s+B+T+B.choose 2+8+15 ≤ 6*n := by
  have h := choose_two_add (n-s) s
  rw [Nat.sub_add_cancel (by omega : s ≤ n)] at h
  have ht' : T = s*(n-s) + s.choose 2 := by omega
  clear ht h
  have hB : B ≤ 8 := by omega
  interval_cases s <;> interval_cases B <;> norm_num [Nat.choose] at * <;> omega

theorem six_numeric (n s B : Nat) (hn : 10 ≤ n) (hs : s ≤ 6)
    (hb : B+2*s=12) : s+s.choose 2+s*B+6+15 ≤ 6*n := by
  have hB : B ≤ 12 := by omega
  interval_cases s <;> interval_cases B <;> norm_num [Nat.choose] at * <;> omega

theorem eight_numeric (n s : Nat) (hn : 10 ≤ n) (hs : s ≤ 8) : s.choose 2+15 ≤ 6*n := by
  interval_cases s <;> norm_num [Nat.choose] <;> omega

end WangSorting.Flips
