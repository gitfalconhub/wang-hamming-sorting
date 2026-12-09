import WangSorting.CoreCertificateSix6
import WangSorting.CoreCertificateSix8
import WangSorting.CoreCertificateSix10

namespace WangSorting.CoreCertificate

open WangSorting.RunProfiles WangSorting.LongRun

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem six_table_2 : check (representativeGood 6 6) 6 [] 2 = true := by decide +kernel
private theorem six_table_4 : check (representativeGood 6 5) 5 [] 4 = true := by decide +kernel
private theorem six_table_12 : check (representativeGood 6 1) 1 [] 12 = true := by decide +kernel
private theorem six_table_14 : check (representativeGood 6 1) 1 [] 14 = true := by decide +kernel
private theorem six_table_16 : check (representativeGood 6 1) 1 [] 16 = true := by decide +kernel

/-- All positive even run counts in the sharp radius-six finite core. -/
theorem sharp_six (ls : List Nat) (he : Even ls.length)
    (hm : ls.length ≤ 16) (hc : ∀ l ∈ ls, 1 ≤ l ∧ l ≤ max 1 (7-ls.length/2))
    (hp : 12 < ls.sum) : 0 ≤ gap (word true ls) 4 6 := by
  obtain ⟨j,hj⟩ := he
  have hpos : 0 < ls.length := by
    by_contra! h
    have hn : ls=[] := List.length_eq_zero_iff.mp (by omega)
    simp [hn] at hp
  have h : ls.length=2 ∨ ls.length=4 ∨ ls.length=6 ∨ ls.length=8 ∨ ls.length=10 ∨ ls.length=12 ∨ ls.length=14 ∨ ls.length=16 := by omega
  rcases h with h | h | h | h | h | h | h | h
  · exact representative_sound 6 6 2 ls h (by decide) (by simpa [h] using hc) hp six_table_2
  · exact representative_sound 6 5 4 ls h (by decide) (by simpa [h] using hc) hp six_table_4
  · exact representative_sound 6 4 6 ls h (by decide) (by simpa [h] using hc) hp six_table_6
  · exact representative_sound 6 3 8 ls h (by decide) (by simpa [h] using hc) hp six_table_8
  · exact representative_sound 6 2 10 ls h (by decide) (by simpa [h] using hc) hp six_table_10
  · exact representative_sound 6 1 12 ls h (by decide) (by simpa [h] using hc) hp six_table_12
  · exact representative_sound 6 1 14 ls h (by decide) (by simpa [h] using hc) hp six_table_14
  · exact representative_sound 6 1 16 ls h (by decide) (by simpa [h] using hc) hp six_table_16

end WangSorting.CoreCertificate
