import WangSorting.CoreCertificateOrbits

namespace WangSorting.CoreCertificate

open WangSorting.RunProfiles WangSorting.LongRun

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

private theorem base_2 : check (orbitGood 5 6) 6 [] 2 = true := by decide +kernel
private theorem base_4 : check (orbitGood 5 5) 5 [] 4 = true := by decide +kernel
private theorem base_6 : check (orbitGood 5 4) 4 [] 6 = true := by decide +kernel
private theorem base_8 : check (orbitGood 5 3) 3 [] 8 = true := by decide +kernel
private theorem base_10 : check (orbitGood 5 2) 2 [] 10 = true := by decide +kernel
private theorem base_12 : check (orbitGood 5 1) 1 [] 12 = true := by decide +kernel
private theorem base_14 : check (orbitGood 5 1) 1 [] 14 = true := by decide +kernel

/-- Every proper strict-cap profile at radius five, including four- and six-run centers. -/
theorem strict_five (ls : List Nat) (he : Even ls.length)
    (hm : ls.length ≤ 14) (hc : ∀ l ∈ ls, 1 ≤ l ∧ l ≤ max 1 (7-ls.length/2))
    (hp : 10 < ls.sum) : 0 ≤ gap (word true ls) 4 5 := by
  obtain ⟨j,hj⟩ := he
  have hpos : 0 < ls.length := by
    by_contra! h
    have hn : ls=[] := List.length_eq_zero_iff.mp (by omega)
    simp [hn] at hp
  have h : ls.length=2 ∨ ls.length=4 ∨ ls.length=6 ∨ ls.length=8 ∨ ls.length=10 ∨ ls.length=12 ∨ ls.length=14 := by omega
  rcases h with h | h | h | h | h | h | h
  · exact orbit_table_sound 5 6 2 ls h (by decide) (by simpa [h] using hc) hp base_2
  · exact orbit_table_sound 5 5 4 ls h (by decide) (by simpa [h] using hc) hp base_4
  · exact orbit_table_sound 5 4 6 ls h (by decide) (by simpa [h] using hc) hp base_6
  · exact orbit_table_sound 5 3 8 ls h (by decide) (by simpa [h] using hc) hp base_8
  · exact orbit_table_sound 5 2 10 ls h (by decide) (by simpa [h] using hc) hp base_10
  · exact orbit_table_sound 5 1 12 ls h (by decide) (by simpa [h] using hc) hp base_12
  · exact orbit_table_sound 5 1 14 ls h (by decide) (by simpa [h] using hc) hp base_14

end WangSorting.CoreCertificate
