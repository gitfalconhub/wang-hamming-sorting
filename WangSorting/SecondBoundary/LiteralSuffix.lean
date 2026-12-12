import WangSorting.SecondBoundary.WordBridge

namespace WangSorting.SecondBoundary.LiteralSuffix

open Finset WangEight.Words _root_.WangSorting.SecondBoundary.WordBridge

private theorem jumps_zero {b} (s : Word (b+1)) (zero : jumps s=0) :
    s = fun _ => s 0 := by
  have neighbor : ∀ i : Fin b, s i.castSucc=s i.succ := by
    simpa [jumps,card_eq_zero,filter_eq_empty_iff] using zero
  funext i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (neighbor i).symm.trans ih

/-- A saturated prefix has only a constant completion. Its constant bit must
match both ends of the prefix. This classifies actual suffix words for all even
cutoffs, and also the bare budget at arbitrary cutoff. -/
theorem saturated_completion {a b k} (p : Word (a+1)) (s : Word (b+1))
    (sat : jumps p=k) :
    budget p s ≤ k ↔ p (Fin.last a)=p 0 ∧ s=fun _ => p 0 := by
  change jumps p+jumps s+(if p (Fin.last a) ≠ s 0 then 1 else 0)+
    (if s (Fin.last b) ≠ p 0 then 1 else 0) ≤ k ↔ _
  rw [sat]
  constructor
  · intro hb
    have z : jumps s=0 := by omega
    have c := jumps_zero s z
    have ee : p (Fin.last a)=s 0 := by split at hb <;> omega
    have ll : s (Fin.last b)=p 0 := by split at hb <;> split at hb <;> omega
    have first : s 0 = p 0 := (congrFun c (Fin.last b)).symm.trans ll
    exact ⟨ee.trans first,c.trans (congrArg (fun v : Fin 2 => fun _ : Fin (b+1) => v) first)⟩
  · rintro ⟨he,rfl⟩
    simp [he,jumps]

theorem saturated_suffix_count {a b k} (p B : Word (a+1)) (h : ℕ)
    (sat : jumps p=k) :
    suffixCount p B b k h = if p (Fin.last a)=p 0 ∧
      hammingDist p B + (if p 0=0 then 0 else b+1) = h then 1 else 0 := by
  have weight : hammingDist (fun _ : Fin (b+1) => p 0) (fun _ => 0) =
      (if p 0=0 then 0 else b+1) := by by_cases hp : p 0=0 <;> simp [hammingDist,hp]
  let P := p (Fin.last a)=p 0 ∧ hammingDist p B+(if p 0=0 then 0 else b+1)=h
  change _ = if P then 1 else 0
  have set_eq : (univ.filter (fun s : Word (b+1) => budget p s ≤ k ∧
      hammingDist p B + hammingDist s (fun _ => 0) = h)) =
      if P then {fun _ => p 0} else ∅ := by
    apply Finset.ext
    intro s
    rw [mem_filter, and_iff_right (mem_univ _),saturated_completion _ _ sat]
    by_cases hp : P
    · rw [if_pos hp, mem_singleton]
      exact ⟨(·.1.2), fun he => ⟨⟨hp.1,he⟩,by simpa [he,weight] using hp.2⟩⟩
    · simp only [if_neg hp,Finset.notMem_empty,iff_false]
      rintro ⟨⟨he,rfl⟩,hw⟩
      exact hp ⟨he,by rwa [←weight]⟩
  unfold suffixCount
  rw [set_eq]
  split <;> simp

/-- At zero suffix weight the only candidate tail is the all-zero word. -/
theorem suffix_count_at_zero {a} (p B : Word (a+1)) (b k : ℕ) :
    suffixCount p B b k (hammingDist p B) =
      if budget p (fun _ : Fin (b+1) => 0) ≤ k then 1 else 0 := by
  unfold suffixCount
  simp only [Nat.add_eq_left,hammingDist_eq_zero]
  by_cases he : budget p (fun _ : Fin (b+1) => 0) ≤ k
  · rw [if_pos he]
    have fs : (univ.filter (fun s : Word (b+1) => budget p s ≤ k ∧ s=fun _ => 0)) = {fun _ => 0} := by
      ext s
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨(·.2), fun h => ⟨h.symm ▸ he,h⟩⟩
    rw [fs,card_singleton]
  · rw [if_neg he,card_eq_zero,filter_eq_empty_iff]
    rintro s _ ⟨h,rfl⟩
    exact he h

/-- At negative suffix weight no completion can enter this shell. -/
theorem suffix_count_below {a} (p B : Word (a+1)) (b k h : ℕ) (below : h<hammingDist p B) :
    suffixCount p B b k h=0 := by
  simp only [suffixCount,card_eq_zero,filter_eq_empty_iff,mem_univ,true_implies]
  rintro s ⟨_,hs⟩
  omega

/-- For a zero-ended two-change candidate the exact endpoint correction at
cutoff four equals minus the full nonempty tail length. -/
theorem two_change_fee {a} (p B : Word (a+1)) (b : ℕ) (jp : jumps p=2)
    (head : p 0=0) (last : p (Fin.last a)=0) :
    (suffixCount p B b 4 (hammingDist p B):ℤ) - ((b:ℤ)+2) = -((b:ℤ)+1) := by
  have budget_ok : budget p (fun _ : Fin (b+1) => 0) ≤ 4 := by
    change jumps p+jumps (fun _ : Fin (b+1) => (0:Fin 2))+
      (if p (Fin.last a) ≠ 0 then 1 else 0)+(if 0 ≠ p 0 then 1 else 0) ≤ 4
    rw [jp]
    simp [jumps,head,last]
  rw [suffix_count_at_zero,if_pos budget_ok]
  push_cast
  ring

end WangSorting.SecondBoundary.LiteralSuffix
