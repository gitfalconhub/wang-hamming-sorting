import WangSorting.SecondBoundary.WordBridge

namespace WangSorting.SecondBoundary.DirectedTail

open Finset WangEight.Words _root_.WangSorting.SecondBoundary.WordBridge

private def different (u v : Fin 2) : ℕ := if u ≠ v then 1 else 0

private def down (u v : Fin 2) : ℕ := if v<u then 1 else 0

def falls {b} (s : Word (b+1)) : ℕ := ∑ i : Fin b, down (s i.castSucc) (s i.succ)

def tailFalls {b} (u v : Fin 2) (s : Word (b+1)) :=
  down u (s 0) + falls s + down (s (Fin.last b)) v

private theorem signed_edge (u v : Fin 2) : different u v + u.val = 2*down u v + v.val := by
  fin_cases u <;> fin_cases v <;> decide

theorem signed_tail {b} (s : Word (b+1)) :
    jumps s + (s 0).val = 2*falls s + (s (Fin.last b)).val := by
  let E (i : Fin b) := different (s i.castSucc) (s i.succ)
  let D (i : Fin b) := down (s i.castSucc) (s i.succ)
  have edge : (∑ i : Fin b, (E i+(s i.castSucc).val)) =
      ∑ i : Fin b, (2*D i + (s i.succ).val) := by
    exact sum_congr rfl (fun i _ => signed_edge _ _)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at edge
  have ends := (Fin.sum_univ_succ (fun i : Fin (b+1) => (s i).val)).symm.trans
    (Fin.sum_univ_castSucc (fun i : Fin (b+1) => (s i).val))
  have total : jumps s = ∑ i : Fin b, E i := by simp [jumps,card_filter,E,different]
  have totalD : falls s = ∑ i : Fin b, D i := rfl
  rw [total,totalD]
  omega

/-- The exact cyclic budget reduces its two seams and all internal tail edges
to the number of downward transitions between the two prescribed prefix bits. -/
theorem signed_budget {a b} (p : Word (a+1)) (s : Word (b+1)) :
    budget p s + (p (Fin.last a)).val =
      jumps p + (p 0).val + 2*tailFalls (p (Fin.last a)) (p 0) s := by
  have l := signed_edge (p (Fin.last a)) (s 0)
  have m := signed_tail s
  have r := signed_edge (s (Fin.last b)) (p 0)
  unfold tailFalls
  change jumps p + jumps s + different (p (Fin.last a)) (s 0) +
    different (s (Fin.last b)) (p 0) + _ = _
  omega

theorem falls_zero {b} (s : Word (b+1)) : falls s = 0 ↔ Monotone s := by
  rw [Fin.monotone_iff_le_succ]
  simp [falls,down]

/-- One available change from a zero right endpoint of the prefix back to a
one left endpoint leaves precisely the nondecreasing binary tails. -/
theorem three_changes_up {a b} (p : Word (a+1)) (s : Word (b+1)) (three : jumps p=3)
    (head : p 0=1) (last : p (Fin.last a)=0) : budget p s ≤ 4 ↔ Monotone s := by
  have law := signed_budget p s
  rw [head,last,three] at law
  have outer : tailFalls 0 1 s = falls s := by
    have lo : ¬s 0 < 0 := by omega
    have hi : ¬(1 : Fin 2) < s (Fin.last b) := by have := (s (Fin.last b)).isLt; omega
    simp [tailFalls,down,lo,hi]
  rw [outer] at law
  rw [← falls_zero]
  change budget p s + 0 = 3+1+2*falls s at law
  omega

private def threshold (n q : ℕ) : Word n := fun i => if n-q ≤ i.val then 1 else 0

private theorem threshold_mono (n q : ℕ) : Monotone (threshold n q) := by
  intro i j hij
  change i.val ≤ j.val at hij
  simp only [threshold]
  split_ifs <;> omega

private theorem threshold_weight (n q : ℕ) (fits : q≤n) :
    hammingDist (threshold n q) (fun _ => 0) = q := by
  unfold hammingDist
  let E := univ.filter (fun i : Fin n => threshold n q i ≠ 0)
  change E.card=q
  have eq : E.image Fin.val = Ico (n-q) n := by
    ext j
    simp only [mem_image, mem_Ico]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have bit : threshold n q i ≠ 0 := (mem_filter.mp hi).2
      by_cases bounded : n-q ≤ i.val
      · exact ⟨bounded,i.isLt⟩
      · simp [threshold,bounded] at bit
    · rintro ⟨lo,hi⟩
      refine ⟨⟨j,hi⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      simp [threshold,lo]
  rw [←card_image_of_injective E Fin.val_injective,eq,Nat.card_Ico]
  omega

private theorem monotone_unique {n} (s t : Word n) (hs : Monotone s) (ht : Monotone t)
    (hw : hammingDist s (fun _ => 0) = hammingDist t (fun _ => 0)) : s=t := by
  let S := univ.filter (fun i => s i ≠ 0)
  let T := univ.filter (fun i => t i ≠ 0)
  have same : S.card=T.card := hw
  have comparable : S ⊆ T ∨ T ⊆ S := by
    by_cases incl : S ⊆ T
    · exact Or.inl incl
    · obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp incl
      have si := (mem_filter.mp hi).2
      have ti : t i=0 := by simpa [T] using hj
      right
      intro j hj
      have tj := (mem_filter.mp hj).2
      have ij : i ≤ j := by
        by_contra! lt
        have := ht lt.le
        rw [ti] at this
        omega
      exact mem_filter.mpr ⟨mem_univ _,by have := hs ij; omega⟩
  have eq : S=T := comparable.elim
    (fun incl => Finset.eq_of_subset_of_card_le incl same.ge)
    (fun incl => (Finset.eq_of_subset_of_card_le incl same.le).symm)
  funext i
  have hi : i∈S ↔ i∈T := eq ▸ Iff.rfl
  simp only [S,T,mem_filter,mem_univ,true_and] at hi
  have := (s i).isLt
  have := (t i).isLt
  omega

/-- For a prefix ending in zero and starting in one, with three changes,
every tail weight in [0,b+1] occurs once. Both constant tail endpoints are included. -/
theorem three_up_count {a b} (p B : Word (a+1)) (q : ℕ) (fits : q≤b+1)
    (three : jumps p=3) (head : p 0=1) (last : p (Fin.last a)=0) :
    suffixCount p B b 4 (hammingDist p B+q) = 1 := by
  unfold suffixCount
  have uniqueTail : (univ.filter (fun s : Word (b+1) => budget p s ≤ 4 ∧
        hammingDist p B + hammingDist s (fun _ => 0) = hammingDist p B+q)) =
      {threshold (b+1) q} := by
    apply Finset.ext
    intro s
    rw [mem_filter,and_iff_right (mem_univ _),mem_singleton,three_changes_up _ _ three head last,
      Nat.add_right_inj]
    constructor
    · rintro ⟨hs,hw⟩
      exact monotone_unique _ _ hs (threshold_mono _ _) (hw.trans (threshold_weight _ _ fits).symm)
    · rintro rfl
      exact ⟨threshold_mono _ _,threshold_weight _ _ fits⟩
  rw [uniqueTail,card_singleton]

theorem complement_budget {a b} (p : Word (a+1)) (s : Word (b+1)) :
    budget (opposite p) (opposite s) = budget p s := by
  unfold budget
  rw [opposite_jumps,opposite_jumps]
  change _ + (if opposite p (Fin.last a) ≠ opposite s 0 then 1 else 0) +
    (if opposite s (Fin.last b) ≠ opposite p 0 then 1 else 0) =
    _ + (if p (Fin.last a) ≠ s 0 then 1 else 0) + (if s (Fin.last b) ≠ p 0 then 1 else 0)
  simp [opposite,mapBits]

/-- Complementation exchanges the two endpoint orientations and tail weights q and M-q,
with the literal middle-shell index recentered on the chosen prefix distance. -/
theorem complement_weight {a b} (p B : Word (a+1)) (k q : ℕ) (fits : q≤b+1) :
    suffixCount p B b k (hammingDist p B+q) =
      suffixCount (opposite p) B b k (hammingDist (opposite p) B + (b+1-q)) := by
  let e : Word (b+1) ≃ Word (b+1) := ⟨opposite,opposite,mapBits_involutive _,mapBits_involutive _⟩
  unfold suffixCount
  apply card_equiv e
  intro s
  simp only [mem_filter,mem_univ,true_and,Nat.add_right_inj]
  change _ ↔ budget (opposite p) (opposite s) ≤ k ∧ hammingDist (opposite s) _ = _
  rw [complement_budget]
  have identity := opposite_dist s (fun _ => 0)
  omega

/-- Three prefix changes leave exactly one suffix of each feasible weight, in
either endpoint orientation, for the literal four-change budget. -/
theorem three_change_count {a b} (p B : Word (a+1)) (q : ℕ) (fits : q≤b+1)
    (three : jumps p=3) : suffixCount p B b 4 (hammingDist p B+q) = 1 := by
  have hpar := WangEight.Normalization.circular_is_even p
  rw [WangEight.Normalization.circular_eq_jumps,three] at hpar
  have neq : p (Fin.last a) ≠ p 0 := by by_contra! he; simp [he] at hpar
  by_cases hh : p 0=1
  · have ht : p (Fin.last a)=0 := by have := (p (Fin.last a)).isLt; omega
    exact three_up_count p B q fits three hh ht
  · have h0 : p 0=0 := by have := (p 0).isLt; omega
    have ht : p (Fin.last a)=1 := by have := (p (Fin.last a)).isLt; omega
    rw [complement_weight p B 4 q fits]
    apply three_up_count (opposite p) B _ (by omega)
    · rwa [opposite_jumps]
    · simp [opposite,mapBits,h0]
    · simp [opposite,mapBits,ht]

end WangSorting.SecondBoundary.DirectedTail
