import WangSorting.Lower.LowerRadiusTransfer
import WangSorting.CoreCertificatePacking

namespace WangSorting.ThreeSlotProofs
open WangEight.Words LongRun CoreCertificate MarkedRuns
open SecondBoundary.MarkedPrefixes SecondBoundary.Combined SecondBoundary.ListSplit

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem gap_packed (xs : List Bool) (d : ℕ) (hn : 0<xs.length)
    (hs : 0<(sortedWord xs).length) :
    gap xs 4 d = (volume (sortedWord xs) 4 d:ℤ) - volume xs 4 d := by
  unfold gap value
  rw [volume_eq _ hn 4 d (by decide),volume_eq _ hs 4 d (by decide)]

/-- Old core 10011011011011, marking site 1 (one-based). -/
def oneMiddle : Marked 0 13 := (Fin.elim0,true,![false,false,true,true,false,true,true,false,true,true,false,true,true])

theorem oneMiddle_values :
    gain oneMiddle 8 3 = 374 ∧
    gain oneMiddle 8 4 = 470 ∧
    gain oneMiddle 8 5 = 535 ∧
    gain oneMiddle 8 6 = 588 ∧
    gain oneMiddle 8 7 = 638 ∧
    gain oneMiddle 8 8 = 688 := by
  simp (discharger := decide) only [gain,newGap,oldGap,gap_packed]
  decide +kernel

theorem oneMiddle_all (M : ℕ) (proper : 3 ≤ M) : 374 ≤ gain oneMiddle 8 M := by
  have h := oneMiddle_values
  refine LowerRadiusTransfer.five_widths oneMiddle 5 5 8 374 (by decide) (by decide)
    (by decide) (by decide +kernel) ?_ ?_ M (by omega) (by omega)
  · intro n _ _ _
    interval_cases n <;> omega
  · change gain oneMiddle 8 7 ≤ gain oneMiddle 8 8
    omega

/-- Old core 10110010011011, marking site 1 (one-based). -/
def low101 : Marked 0 13 := (Fin.elim0,true,![false,true,true,false,false,true,false,false,true,true,false,true,true])

theorem low101_values :
    gain low101 8 3 = 347 ∧
    gain low101 8 4 = 432 ∧
    gain low101 8 5 = 481 ∧
    gain low101 8 6 = 519 ∧
    gain low101 8 7 = 556 ∧
    gain low101 8 8 = 593 := by
  simp (discharger := decide) only [gain,newGap,oldGap,gap_packed]
  decide +kernel

theorem low101_all (M : ℕ) (proper : 3 ≤ M) : 347 ≤ gain low101 8 M := by
  have h := low101_values
  refine LowerRadiusTransfer.five_widths low101 5 5 8 347 (by decide) (by decide)
    (by decide) (by decide +kernel) ?_ ?_ M (by omega) (by omega)
  · intro n _ _ _
    interval_cases n <;> omega
  · change gain low101 8 7 ≤ gain low101 8 8
    omega

/-- Old core 1011011011011001, marking site 2 (one-based). -/
def low010 : Marked 1 14 := (![true],false,![true,true,false,true,true,false,true,true,false,true,true,false,false,true])

theorem low010_values :
    gain low010 9 3 = 522 ∧
    gain low010 9 4 = 578 ∧
    gain low010 9 5 = 600 ∧
    gain low010 9 6 = 612 ∧
    gain low010 9 7 = 633 ∧
    gain low010 9 8 = 657 := by
  simp (discharger := decide) only [gain,newGap,oldGap,gap_packed]
  decide +kernel

theorem low010_all (M : ℕ) (proper : 3 ≤ M) : 522 ≤ gain low010 9 M := by
  have h := low010_values
  refine LowerRadiusTransfer.five_widths low010 6 5 9 522 (by decide) (by decide)
    (by decide) (by decide +kernel) ?_ ?_ M (by omega) (by omega)
  · intro n _ _ _
    interval_cases n <;> omega
  · change gain low010 9 7 ≤ gain low010 9 8
    omega

end WangSorting.ThreeSlotProofs
