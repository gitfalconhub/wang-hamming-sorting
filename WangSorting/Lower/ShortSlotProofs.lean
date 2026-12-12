import WangSorting.Lower.LowerRadiusTransfer
import WangSorting.CoreCertificatePacking

namespace WangSorting.ShortSlotProofs
open WangEight.Words LongRun CoreCertificate MarkedRuns
open SecondBoundary.MarkedPrefixes SecondBoundary.Combined SecondBoundary.ListSplit

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem gap_packed (xs : List Bool) (d : ℕ) (hn : 0<xs.length)
    (hs : 0<(sortedWord xs).length) :
    gap xs 4 d = (volume (sortedWord xs) 4 d:ℤ) - volume xs 4 d := by
  unfold gap value
  rw [volume_eq _ hn 4 d (by decide),volume_eq _ hs 4 d (by decide)]

/-- For a perfect three-pair prescription on 1^u 0^(N-u), this is the
extra loss when a fourth change is added entering extra t. -/
def cutLoss (N u t : ℕ) (start : Bool) : ℕ :=
  if start then t-1+(if t ≤ u then 1 else 0)
  else N-t+1+(if u < t then 1 else 0)

/-- Either score d+1 with no old preimage or a split at the marked site
with the first two distances available. The zero-only order may first be reversed. -/
def usable (N u i m t : ℕ) (start : Bool) : Prop :=
  1 ≤ t ∧ t ≤ N ∧
  ((cutLoss N u t start = 2 ∧ (m=0 ∨ (if start then t ≤ i else i ≤ t))) ∨
   (cutLoss N u t start = 1 ∧ 1≤m ∧ t=i))

theorem choose_cut (N u i m : ℕ) (start : Bool)
    (large : 6 ≤ N) (len : u ≤ N) (pos : 1 ≤ i) (bound : i ≤ N)
    (rev : u=0 → 2 ≤ i) :
    ∃ t, usable N u i m t start := by
  cases start
  · by_cases e : u=N
    · by_cases a : i=N ∧ 1≤m
      · refine ⟨i, ?_⟩
        simp [usable,cutLoss]
        split_ifs <;> omega
      · refine ⟨N-1, ?_⟩
        simp [usable,cutLoss]
        split_ifs <;> omega
    · refine ⟨N, ?_⟩
      simp [usable,cutLoss]
      split_ifs <;> omega
  · by_cases h : 2 ≤ u
    · by_cases a : i=1 ∧ 1≤m
      · refine ⟨i, ?_⟩
        simp [usable,cutLoss]
        split_ifs <;> omega
      · refine ⟨2, ?_⟩
        simp [usable,cutLoss,h]
        omega
    · by_cases a : i≤2 ∧ 1≤m
      · refine ⟨i, ?_⟩
        simp [usable,cutLoss]
        split_ifs <;> omega
      · refine ⟨3, ?_⟩
        simp [usable,cutLoss]
        omega

/-- Old core 1011011011011001, marking site 1 (one-based). -/
def twoBlocks : Marked 0 15 := (Fin.elim0,true,![false,true,true,false,true,true,false,true,true,false,true,true,false,false,true])

theorem twoBlocks_values :
    gain twoBlocks 9 3 = 547 ∧
    gain twoBlocks 9 4 = 634 ∧
    gain twoBlocks 9 5 = 691 ∧
    gain twoBlocks 9 6 = 738 ∧
    gain twoBlocks 9 7 = 784 ∧
    gain twoBlocks 9 8 = 830 := by
  simp (discharger := decide) only [gain,newGap,oldGap,gap_packed]
  decide +kernel

theorem twoBlocks_all (M : ℕ) (proper : 3 ≤ M) : 547 ≤ gain twoBlocks 9 M := by
  have h := twoBlocks_values
  refine LowerRadiusTransfer.five_widths twoBlocks 6 5 9 547 (by decide) (by decide)
    (by decide) (by decide +kernel) ?_ ?_ M (by omega) (by omega)
  · intro n _ _ _
    interval_cases n <;> omega
  · change gain twoBlocks 9 7 ≤ gain twoBlocks 9 8
    omega

/-- Old core 1011011011011011, marking site 1 (one-based). -/
def allOnes : Marked 0 15 := (Fin.elim0,true,![false,true,true,false,true,true,false,true,true,false,true,true,false,true,true])

theorem allOnes_values :
    gain allOnes 9 3 = 600 ∧
    gain allOnes 9 4 = 710 ∧
    gain allOnes 9 5 = 770 ∧
    gain allOnes 9 6 = 812 ∧
    gain allOnes 9 7 = 850 ∧
    gain allOnes 9 8 = 888 := by
  simp (discharger := decide) only [gain,newGap,oldGap,gap_packed]
  decide +kernel

theorem allOnes_all (M : ℕ) (proper : 3 ≤ M) : 600 ≤ gain allOnes 9 M := by
  have h := allOnes_values
  refine LowerRadiusTransfer.five_widths allOnes 6 5 9 600 (by decide) (by decide)
    (by decide) (by decide +kernel) ?_ ?_ M (by omega) (by omega)
  · intro n _ _ _
    interval_cases n <;> omega
  · change gain allOnes 9 7 ≤ gain allOnes 9 8
    omega

/-- Old core 101001001001001001, marking site 2 (one-based). -/
def allZeros : Marked 1 16 := (![true],false,![true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true])

theorem allZeros_values :
    gain allZeros 10 3 = 686 ∧
    gain allZeros 10 4 = 665 ∧
    gain allZeros 10 5 = 646 ∧
    gain allZeros 10 6 = 644 ∧
    gain allZeros 10 7 = 652 ∧
    gain allZeros 10 8 = 664 := by
  simp (discharger := decide) only [gain,newGap,oldGap,gap_packed]
  decide +kernel

theorem allZeros_all (M : ℕ) (proper : 3 ≤ M) : 644 ≤ gain allZeros 10 M := by
  have h := allZeros_values
  refine LowerRadiusTransfer.five_widths allZeros 7 5 10 644 (by decide) (by decide)
    (by decide) (by decide +kernel) ?_ ?_ M (by omega) (by omega)
  · intro n _ _ _
    interval_cases n <;> omega
  · change gain allZeros 10 7 ≤ gain allZeros 10 8
    omega

end WangSorting.ShortSlotProofs
