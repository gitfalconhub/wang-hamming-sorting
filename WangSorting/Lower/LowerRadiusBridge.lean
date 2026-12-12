import WangSorting.Lower.LowerRadiusLedger
import WangSorting.Lower.LowerRadiusBudget

namespace WangSorting.LowerRadiusBridge

open Finset WangEight.Words LongRun LowerRadiusLedger LowerRadiusBudget
open SecondBoundary.WordBridge SecondBoundary.ListSplit SecondBoundary.ShellCorrections
open SecondBoundary.LowerClassification SecondBoundary.TripleSorting
open SecondBoundary.MarkedPrefixes SecondBoundary.Growth SecondBoundary.Combined
open SecondBoundary.WindowCounts

def cap {a} (B : Fin (a+1) → Bool) (d : ℕ) : Prop :=
  ∀ y : Word (a+1), jumps y ≤ 3 → hammingDist y (bits B) ≤ d+jumps y

def X {a} (B : Fin (a+1) → Bool) (h : ℕ) : ℤ :=
  boundaryCount (bits B) 2 h

def R {a} (B : Fin (a+1) → Bool) (h : ℕ) : ℤ :=
  ((univ.filter fun y : Word (a+1) => jumps y=3 ∧ hammingDist y (bits B)=h).card:ℤ)

def atom (r : ℕ) (u : Fin 2) (v h : ℕ) (M : ℤ) : ℤ :=
  (if r=4 ∧ u=0 ∧ v=h then 1 else 0) -
  M*(if r=2 ∧ u=0 ∧ v=h then 1 else 0) -
  (M+2)*(if r=2 ∧ u=0 ∧ v=h+1 then 1 else 0) -
  (if r=3 ∧ v=h+1 then 1 else 0) -
  (if r=3 ∧ v=h+2 then 1 else 0)

theorem atom_exact (r : ℕ) (u : Fin 2) (v h : ℕ) (M : ℤ)
    (low : r ≤ 3 → v < h+r) :
    fee r u M ((v:ℤ)-h) = 2 * atom r u v h M := by
  unfold fee
  by_cases lt : v<h
  · rw [if_pos (by omega)]
    simp [atom,show v≠h by omega,show v≠h+1 by omega,show v≠h+2 by omega]
  rw [if_neg (by omega)]
  by_cases eq : v=h
  · subst v
    have pos : 1 ≤ r := by omega
    rw [sub_self,if_pos rfl]
    match r with
    | 0 => omega
    | 1 | 2 | 3 | 4 | k+5 =>
      by_cases z : u=0 <;> simp [atZero,atom,z]
  rw [if_neg (by omega)]
  match r with
  | 0 | 1 => omega
  | 2 =>
    rw [show v=h+1 by omega]
    by_cases z : u=0 <;> simp [atom,z]
    ring
  | 3 =>
    rcases (show v=h+1 ∨ v=h+2 by omega) with rfl|rfl <;> simp [atom]
  | 4 | k+5 => simp [atom,eq]

theorem shell_exact {a} (B : Fin (a+1) → Bool) (d h b : ℕ)
    (bounded : cap B d) (lo : d < h) :
    shellFee (bits B) b h = 2*((boundaryCount (bits B) 4 h:ℤ)
      - (b+1:ℕ)*X B h - ((b+1:ℕ)+2:ℤ)*X B (h+1) - R B (h+1) - R B (h+2)) := by
  unfold shellFee
  have row (y : Word (a+1)) :=
    atom_exact (jumps y) (y 0) (hammingDist y (bits B)) h (b+1:ℕ)
      (fun c => lt_of_le_of_lt (bounded y c) (by omega))
  rw [sum_congr rfl (fun y _ => row y)]
  simp only [atom,X,R,boundaryCount,← mul_sum,sum_sub_distrib,← Finset.sum_filter,
    sum_const,nsmul_eq_mul,mul_one]

def active (m : ℕ) (M X₁ X₂ R₂ R₃ : ℤ) : ℤ :=
  if m=0 then 0 else M*X₁+(M+2)*X₂+R₂+R₃+(if m=1 then 0 else M*X₂+R₃)

theorem total {a} (B : Fin (a+1) → Bool) (n d b m : ℕ)
    (bounded : cap B d) (width : n=2*d+1+m) :
    ∑ h ∈ heights n d, shellFee (bits B) b h =
      2*(((literal B n d 4).card:ℤ) -
        active m (b+1:ℕ) (X B (d+1)) (X B (d+2)) (R B (d+2)) (R B (d+3))) := by
  let M : ℤ := (b+1:ℕ)
  let loss := fun h => M*X B h + (M+2)*X B (h+1) + R B (h+1) + R B (h+2)
  have xx (h : ℕ) (gt : d+2<h) : X B h = 0 := by
    simp only [X,boundaryCount,Nat.cast_eq_zero,card_eq_zero,filter_eq_empty_iff]
    intro y _ c
    have := bounded y (by omega)
    omega
  have rr (h : ℕ) (gt : d+3<h) : R B h = 0 := by
    simp only [R,Nat.cast_eq_zero,card_eq_zero,filter_eq_empty_iff]
    intro y _ c
    have := bounded y (by omega)
    omega
  have row (h : ℕ) (hh : h ∈ heights n d) :
      shellFee (bits B) b h =
      2*((boundaryCount (bits B) 4 h:ℤ) -
      ((if d+1=h then loss (d+1) else 0) +
       (if d+2=h then M*X B (d+2)+R B (d+3) else 0))) := by
    have lo := (mem_Ioo.mp hh).1
    rw [shell_exact _ d _ _ bounded lo]
    by_cases h1 : d+1=h
    · subst h; simp [loss,M]; ring
    by_cases h2 : d+2=h
    · subst h; simp only [if_neg h1,ite_true,xx (d+2+1) (by omega),rr (d+2+2) (by omega)]
      unfold M; ring
    rw [if_neg h1,if_neg h2,xx h (by omega),xx (h+1) (by omega),rr (h+1) (by omega),
      rr (h+2) (by omega)]
    ring
  rw [sum_congr rfl row,← mul_sum,sum_sub_distrib,← Nat.cast_sum,four_change_slab,
    sum_add_distrib,sum_ite_eq,sum_ite_eq]
  have first : d+1 ∈ heights n d ↔ m ≠ 0 := by rw [heights,mem_Ioo]; omega
  have second : d+2 ∈ heights n d ↔ 2 ≤ m := by rw [heights,mem_Ioo]; omega
  rw [if_congr first rfl rfl,if_congr second rfl rfl]
  unfold active loss M
  split_ifs <;> first | omega | ring

theorem ordinary {a} (B : Fin (a+1) → Bool) (d b m : ℕ)
    (pos : 0 < (List.ofFn B).count true) (short : (List.ofFn B).count true ≤ d)
    (bounded : cap B d) (width : a+1+(b+1)=2*d+1+m) :
    gap (List.ofFn B ++ List.replicate (b+1) false) 4 d =
      4*(m:ℤ)*count101 (List.ofFn B) + (literal B (a+1+(b+1)) d 4).card -
      active m (b+1:ℕ) (X B (d+1)) (X B (d+2)) (R B (d+2)) (R B (d+3)) := by
  generalize wt : (List.ofFn B).count true=t at pos short
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have le : w≤a := by
    have := List.count_le_length (l:=List.ofFn B) (a:=true)
    simp only [List.length_ofFn] at this
    omega
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
  have eq := signed_gap B d b wt (by omega)
  dsimp only at eq
  let C := fun _ : Fin (w+1) => true
  have empty : ∑ h ∈ heights (w+z+1+(b+1)) d, shellFee (bits C) (b+z) h=0 := by
    apply sum_eq_zero
    intro h hh
    rw [←sum_exact]
    exact lowerSum_short _ _ _ (lt_of_le_of_lt short (mem_Ioo.mp hh).1)
  rw [total _ _ _ _ m bounded width,empty,show w+z+1+(b+1)-2*d-1=m by omega] at eq
  linarith only [eq]

theorem difference (m : ℕ) (M X₁ X₂ R₂ R₃ Y₁ Y₂ T₂ T₃ : ℤ) :
    active (m+1) M Y₁ Y₂ T₂ T₃ - active m M X₁ X₂ R₂ R₃ =
    cost m M (Y₁+Y₂) Y₂ X₁ X₂ + threeCost m R₂ R₃ T₂ T₃ := by
  unfold active cost threeCost
  split_ifs <;> first | contradiction | omega | ring

set_option maxHeartbeats 1200000 in
theorem gain {l r} (B : Marked l r) (d b m : ℕ)
    (pos : 0 < (oldBits B).count true) (short : (newBits B B.2.1).count true ≤ d)
    (oldCap : cap (@pack l r B) d) (newCap : cap (@packTwo l r B B.2.1) d)
    (width : l+(r+1)+(b+1)=2*d+1+m) :
    let A := @pack l r B
    let C := @packTwo l r B B.2.1
    let t := (count101 (oldBits B):ℤ)
    let t' := (count101 (newBits B B.2.1):ℤ)
    4*t'+4*(m:ℤ)*(t'-t) -
      cost m (b+1:ℕ) (X C (d+1)+X C (d+2)) (X C (d+2)) (X A (d+1)) (X A (d+2)) -
      threeCost m (R A (d+2)) (R A (d+3)) (R C (d+2)) (R C (d+3)) ≤
      newGap B (b+1) d - oldGap B (b+1) d := by
  let n := l+(r+1)+(b+1)
  have more : (oldBits B).count true ≤ (newBits B B.2.1).count true := by
    simp only [oldBits,newBits,List.count_append,List.count_cons,List.count_nil]
    omega
  have old := ordinary (a:=l+r) (@pack l r B) d b m
    (by rwa [ofFn_pack]) (by rw [ofFn_pack]; omega) oldCap (by omega)
  have new := ordinary (a:=l+r+1) (@packTwo l r B B.2.1) d b (m+1)
    (by rw [ofFn_packTwo]; omega) (by rwa [ofFn_packTwo]) newCap (by omega)
  rw [ofFn_pack,show l+r+1+(b+1)=n by rfl] at old
  rw [ofFn_packTwo,show l+r+1+1+(b+1)=n+1 by unfold n; omega,Nat.cast_add,Nat.cast_one] at new
  have mc : ((literal (@pack l r B) n d 4).card:ℤ) ≤
      (literal (@packTwo l r B B.2.1) (n+1) d 4).card :=
    by exact_mod_cast saturated_literal_mono B n d 4
  dsimp only
  unfold oldGap newGap
  rw [new,old,sub_sub _ (cost _ _ _ _ _ _) _,←difference]
  linarith only [mc]

/- Conditional only on rank bounds and finite prefix and triple estimates.
All sums, both ordinary volumes and the padding length are explicit. -/
set_option maxHeartbeats 1300000 in
theorem from_counts {l r} (B : Marked l r) (d b m : ℕ)
    (pos : 0 < (oldBits B).count true) (short : (newBits B B.2.1).count true ≤ d)
    (oldCap : cap (@pack l r B) d) (newCap : cap (@packTwo l r B B.2.1) d)
    (width : l+(r+1)+(b+1)=2*d+1+m)
    (p N S A W Z Y : ℤ) (hp : 4 ≤ p) (hn : 5 ≤ N) (pad : ((b+1:ℕ):ℤ) = N-3+m)
    (cub : 25*Z ≤ (p+2)^3) (sq : 4*Y ≤ 3*(p+2)^2-8) :
    let O := @pack l r B
    let C := @packTwo l r B B.2.1
    let T := (count101 (newBits B B.2.1):ℤ)
    let D := T-(count101 (oldBits B):ℤ)
    let U := X C (d+2)
    let Q := X C (d+1)+U
    let X₁ := X O (d+1)
    let X₂ := X O (d+2)
    0 ≤ A → A ≤ U → 0 ≤ W → A ≤ X₂ → U ≤ X₁+X₂ →
    Q ≤ 4*U+W+6 → D ≥ U-A+2 →
    (N-2)*U+(N-3)*W ≤ S →
    Q+U-X₁-2*X₂ ≤ 4*D-2 →
    R C (d+3) ≤ R O (d+2)+R O (d+3) →
    3*(R C (d+2)+R C (d+3)) ≤ p*(p-1)*(p-2)+9*Z+3*Y →
    6*T ≥ (p+1)*p*(p-1)+6*(S+p+2*N-4) →
    2*((b+1:ℕ):ℤ)+7 ≤ newGap B (b+1) d - oldGap B (b+1) d := by
  intro O C T D U Q X₁ X₂ an au wn ax recover moves hit incidences motion contract moved triples
  have fixedSite : Q ≤ 4*D+4*A+W-2 := by linarith only [moves,hit]
  have counted : (N-3)*Q ≤ 4*S-4*U+(9-3*N)*W+6*(N-3) := by
    have upper := mul_le_mul_of_nonneg_left moves (show 0 ≤ N-3 by omega)
    linarith only [upper,incidences]
  have windows := window_bound hn (Nat.cast_nonneg m) an au wn ax recover fixedSite counted motion
  rw [←pad] at windows
  have positive : 0 ≤ R O (d+3) := by unfold R; positivity
  have rank := three_bound (m:=(m:ℤ)) positive contract moved
  have direct := gain B d b m pos short oldCap newCap width
  change 4*T+4*(m:ℤ)*D-cost m (b+1:ℕ) Q U X₁ X₂ -
    threeCost m (R O (d+2)) (R O (d+3)) (R C (d+2)) (R C (d+3)) ≤ _ at direct
  rw [sub_right_comm] at direct
  have final := finish hp cub sq triples rank windows direct
  rwa [←pad] at final

end WangSorting.LowerRadiusBridge
