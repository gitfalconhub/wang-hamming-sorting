import WangSorting.CoreCertificatePacking

namespace WangSorting.CoreCertificate

open WangSorting.RunProfiles WangSorting.LongRun

/-- Test one run-length profile, skipping the radii outside the conjecture's domain. -/
def good (d : Nat) (ls : List Nat) : Bool :=
  let xs := word true ls
  if 2*d < xs.length then decide (volume xs 4 d ≤ volume (sortedWord xs) 4 d) else true

theorem good_sound (d : Nat) (ls : List Nat) (hd : 2*d < ls.sum)
    (h : good d ls = true) : 0 ≤ gap (word true ls) 4 d := by
  let xs := word true ls
  have proper : 2*d < xs.length := by simpa [xs] using hd
  have length_sorted : (sortedWord xs).length = xs.length := by
    rw [word_length_counts, count_sorted_false, count_sorted_true, ← word_length_counts]
  change (if 2*d < xs.length then decide (volume xs 4 d ≤ volume (sortedWord xs) 4 d) else true) = true at h
  simp only [if_pos proper, decide_eq_true_eq] at h
  rw [volume_eq xs (by omega) 4 d (by decide), volume_eq (sortedWord xs) (by omega) 4 d (by decide)] at h
  change 0 ≤ (WangEight.Original.volume _ 4 d (asWord (sortedWord xs)) : ℤ) -
    WangEight.Original.volume _ 4 d (asWord xs)
  exact sub_nonneg.mpr (by exact_mod_cast h)

/-- Recursively check every continuation of a built using sizes in [1, cap]. -/
def check (test : List Nat → Bool) (cap : Nat) (built : List Nat) : Nat → Bool
  | 0 => test built
  | m+1 => (List.range cap).all fun n => check test cap (built ++ [n+1]) m

theorem check_sound (test : List Nat → Bool) (cap : Nat) (ls built : List Nat)
    (hcap : ∀ l ∈ ls, 1 ≤ l ∧ l ≤ cap)
    (h : check test cap built ls.length = true) : test (built ++ ls) = true := by
  induction ls generalizing built with
  | nil => simpa [check] using h
  | cons l ls ih =>
    obtain ⟨hp,hu⟩ := hcap l (by simp)
    have hh : (List.range cap).all (fun n => check test cap (built++[n+1]) ls.length) = true := h
    have child := List.all_eq_true.mp hh (l-1) (List.mem_range.mpr (by omega))
    rw [show l-1+1=l by omega] at child
    simpa using ih (built++[l]) (fun v hv => hcap v (by simp [hv])) child

/-- Generic adapter for any kernel-verified table of bounded run profiles. -/
theorem table_sound (d cap m : Nat) (ls : List Nat) (hlen : ls.length=m)
    (hcap : ∀ l ∈ ls, 1 ≤ l ∧ l ≤ cap) (hd : 2*d < ls.sum)
    (table : check (good d) cap [] m = true) : 0 ≤ gap (word true ls) 4 d := by
  apply good_sound _ _ hd
  simpa using check_sound (good d) cap ls [] hcap (hlen ▸ table)

end WangSorting.CoreCertificate
