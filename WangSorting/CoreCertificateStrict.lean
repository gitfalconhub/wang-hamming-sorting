import WangSorting.CoreCertificateSmall

namespace WangSorting.CoreCertificate

open WangSorting.RunProfiles WangSorting.LongRun

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private theorem base_3_2 : check (good 3) 4 [] 2 = true := by decide +kernel
private theorem base_3_4 : check (good 3) 3 [] 4 = true := by decide +kernel
private theorem base_3_6 : check (good 3) 2 [] 6 = true := by decide +kernel
private theorem base_3_8 : check (good 3) 1 [] 8 = true := by decide +kernel
private theorem base_3_10 : check (good 3) 1 [] 10 = true := by decide +kernel

/-- All strict-cap profiles at radius 3, covering every possible nonzero-volume run count. -/
theorem strict_three (ls : List Nat) (he : Even ls.length)
    (hm : ls.length ≤ 10) (hc : ∀ l ∈ ls, 1 ≤ l ∧ l ≤ max 1 (5-ls.length/2))
    (hp : 6 < ls.sum) : 0 ≤ gap (word true ls) 4 3 := by
  obtain ⟨j,hj⟩ := he
  have hpos : 0 < ls.length := by
    by_contra! h
    have hn : ls=[] := List.length_eq_zero_iff.mp (by omega)
    simp [hn] at hp
  have h : ls.length=2 ∨ ls.length=4 ∨ ls.length=6 ∨ ls.length=8 ∨ ls.length=10 := by omega
  rcases h with h | h | h | h | h
  · exact table_sound 3 4 2 ls h (by simpa [h] using hc) hp base_3_2
  · exact table_sound 3 3 4 ls h (by simpa [h] using hc) hp base_3_4
  · exact table_sound 3 2 6 ls h (by simpa [h] using hc) hp base_3_6
  · exact table_sound 3 1 8 ls h (by simpa [h] using hc) hp base_3_8
  · exact table_sound 3 1 10 ls h (by simpa [h] using hc) hp base_3_10

private theorem base_4_2 : check (good 4) 5 [] 2 = true := by decide +kernel
private theorem base_4_4 : check (good 4) 4 [] 4 = true := by decide +kernel
private theorem base_4_6 : check (good 4) 3 [] 6 = true := by decide +kernel
private theorem base_4_8 : check (good 4) 2 [] 8 = true := by decide +kernel
private theorem base_4_10 : check (good 4) 1 [] 10 = true := by decide +kernel
private theorem base_4_12 : check (good 4) 1 [] 12 = true := by decide +kernel

/-- All strict-cap profiles at radius 4, covering every possible nonzero-volume run count. -/
theorem strict_four (ls : List Nat) (he : Even ls.length)
    (hm : ls.length ≤ 12) (hc : ∀ l ∈ ls, 1 ≤ l ∧ l ≤ max 1 (6-ls.length/2))
    (hp : 8 < ls.sum) : 0 ≤ gap (word true ls) 4 4 := by
  obtain ⟨j,hj⟩ := he
  have hpos : 0 < ls.length := by
    by_contra! h
    have hn : ls=[] := List.length_eq_zero_iff.mp (by omega)
    simp [hn] at hp
  have h : ls.length=2 ∨ ls.length=4 ∨ ls.length=6 ∨ ls.length=8 ∨ ls.length=10 ∨ ls.length=12 := by omega
  rcases h with h | h | h | h | h | h
  · exact table_sound 4 5 2 ls h (by simpa [h] using hc) hp base_4_2
  · exact table_sound 4 4 4 ls h (by simpa [h] using hc) hp base_4_4
  · exact table_sound 4 3 6 ls h (by simpa [h] using hc) hp base_4_6
  · exact table_sound 4 2 8 ls h (by simpa [h] using hc) hp base_4_8
  · exact table_sound 4 1 10 ls h (by simpa [h] using hc) hp base_4_10
  · exact table_sound 4 1 12 ls h (by simpa [h] using hc) hp base_4_12

end WangSorting.CoreCertificate
