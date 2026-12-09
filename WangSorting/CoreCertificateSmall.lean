import WangSorting.CoreCertificate

namespace WangSorting.CoreCertificate

open WangSorting.RunProfiles WangSorting.LongRun

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem three_table_eight : check (good 3) 1 [] 8 = true := by decide +kernel
private theorem three_table_ten : check (good 3) 1 [] 10 = true := by decide +kernel

private theorem sum_units (ls : List Nat) (hc : ∀ l ∈ ls, 1 ≤ l ∧ l ≤ 1) :
    ls.sum = ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hl := hc l (by simp)
    have htail := ih (fun v hv => hc v (by simp [hv]))
    simp only [List.sum_cons,List.length_cons]
    omega

/-- Complete old-cap radius-three core: every even positive run count up to ten
and every profile of positive lengths at most one in the proper radius range. -/
theorem cap_one_radius_three (ls : List Nat) (he : Even ls.length)
    (hm : ls.length ≤ 10) (hc : ∀ l ∈ ls, 1 ≤ l ∧ l ≤ 1) (hd : 6 < ls.sum) :
    0 ≤ gap (word true ls) 4 3 := by
  have hs := sum_units ls hc
  obtain ⟨a,ha⟩ := he
  have h : ls.length=8 ∨ ls.length=10 := by omega
  rcases h with h | h
  · exact table_sound 3 1 8 ls h hc hd three_table_eight
  · exact table_sound 3 1 10 ls h hc hd three_table_ten

end WangSorting.CoreCertificate
