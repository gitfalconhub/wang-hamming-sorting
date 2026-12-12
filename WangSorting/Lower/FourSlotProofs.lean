import WangSorting.Lower.LowerRadiusTransfer
import WangSorting.CoreCertificatePacking

namespace WangSorting.FourSlotProofs
open WangEight.Words LongRun CoreCertificate MarkedRuns
open SecondBoundary.MarkedPrefixes SecondBoundary.Combined SecondBoundary.ListSplit

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem gap_packed (xs : List Bool) (d : ℕ) (hn : 0<xs.length)
    (hs : 0<(sortedWord xs).length) :
    gap xs 4 d = (volume (sortedWord xs) 4 d:ℤ) - volume xs 4 d := by
  unfold gap value
  rw [volume_eq _ hn 4 d (by decide),volume_eq _ hs 4 d (by decide)]

def penalty (v : ℕ) : ℤ :=
  if v=0 then 7 else if v=1 then 4 else if v=2 then 1 else 0

/-- Three active pairs, with complementary initial bits on the extras. -/
theorem three_pairs (u v : ℕ) (size : 6 ≤ u+v) :
    penalty u+penalty v ≤ 7 ∧
    (1 ≤ u → 1 ≤ v → penalty u+penalty v ≤ 4) ∧
    (2 ≤ u → 2 ≤ v → penalty u+penalty v ≤ 1) := by
  unfold penalty
  split_ifs <;> omega

/-- The three possible cubic terms of indefinite sign after doubling
the binomial expansion, plus the two reserved quadratic coefficients. -/
theorem compensate (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ -6*a*b*c+3*b*(a*(a-1)+c*(c-1))+4*b*(a+c) := by
  have h := mul_nonneg hb (show 0 ≤ 3*(a-c)^2+a+c by nlinarith [sq_nonneg (a-c)])
  linarith only [h]

theorem all_widths (low slope : ℤ) (m : ℕ)
    (start : 180 ≤ low) (inc : 6 ≤ slope) :
    180+6*(m:ℤ) ≤ low+(m:ℤ)*slope := by
  linarith only [start,mul_le_mul_of_nonneg_left inc (Nat.cast_nonneg (α:=ℤ) m)]

/-- Core 10011001001001 with site 1 marked, counting from one. -/
def fourBlocks : Marked 0 13 := (Fin.elim0,true,![false,false,true,true,false,false,true,false,false,true,false,false,true])

theorem fourBlocks_values :
    gain fourBlocks 8 3 = 378 ∧
    gain fourBlocks 8 4 = 470 ∧
    gain fourBlocks 8 5 = 537 ∧
    gain fourBlocks 8 6 = 595 ∧
    gain fourBlocks 8 7 = 652 ∧
    gain fourBlocks 8 8 = 709 := by
  simp (discharger := decide) only [gain,newGap,oldGap,gap_packed]
  decide +kernel

theorem fourBlocks_all (M : ℕ) (proper : 3 ≤ M) : 378 ≤ gain fourBlocks 8 M := by
  have h := fourBlocks_values
  refine LowerRadiusTransfer.five_widths fourBlocks 5 5 8 378 (by decide) (by decide)
    (by decide) (by decide +kernel) ?_ ?_ M (by omega) (by omega)
  · intro n _ _ _
    interval_cases n <;> omega
  · change gain fourBlocks 8 7 ≤ gain fourBlocks 8 8
    omega

/-- Core 11011001101101 with site 13 marked, counting from one. -/
def copyZero : Marked 12 1 := (![true,true,false,true,true,false,false,true,true,false,true,true],false,![true])

theorem copyZero_values :
    gain copyZero 8 3 = 351 ∧
    gain copyZero 8 4 = 444 ∧
    gain copyZero 8 5 = 482 ∧
    gain copyZero 8 6 = 492 ∧
    gain copyZero 8 7 = 506 ∧
    gain copyZero 8 8 = 522 := by
  simp (discharger := decide) only [gain,newGap,oldGap,gap_packed]
  decide +kernel

theorem copyZero_all (M : ℕ) (proper : 3 ≤ M) : 351 ≤ gain copyZero 8 M := by
  have h := copyZero_values
  refine LowerRadiusTransfer.five_widths copyZero 5 5 8 351 (by decide) (by decide)
    (by decide) (by decide +kernel) ?_ ?_ M (by omega) (by omega)
  · intro n _ _ _
    interval_cases n <;> omega
  · change gain copyZero 8 7 ≤ gain copyZero 8 8
    omega

/-- Core 10110011011001 with site 1 marked, counting from one. -/
def copyOne : Marked 0 13 := (Fin.elim0,true,![false,true,true,false,false,true,true,false,true,true,false,false,true])

theorem copyOne_values :
    gain copyOne 8 3 = 351 ∧
    gain copyOne 8 4 = 421 ∧
    gain copyOne 8 5 = 468 ∧
    gain copyOne 8 6 = 512 ∧
    gain copyOne 8 7 = 556 ∧
    gain copyOne 8 8 = 600 := by
  simp (discharger := decide) only [gain,newGap,oldGap,gap_packed]
  decide +kernel

theorem copyOne_all (M : ℕ) (proper : 3 ≤ M) : 351 ≤ gain copyOne 8 M := by
  have h := copyOne_values
  refine LowerRadiusTransfer.five_widths copyOne 5 5 8 351 (by decide) (by decide)
    (by decide) (by decide +kernel) ?_ ?_ M (by omega) (by omega)
  · intro n _ _ _
    interval_cases n <;> omega
  · change gain copyOne 8 7 ≤ gain copyOne 8 8
    omega

end WangSorting.FourSlotProofs
