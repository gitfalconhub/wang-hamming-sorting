import WangSorting.FourFlips
import WangSorting.Theorem

namespace WangSorting.SortedLower
open Finset WangEight.Words WangSorting.Flips

private def nextSet {n} [NeZero n] (a : Finset (Fin n)) := a.image (· + 1)
private def prevSet {n} [NeZero n] (a : Finset (Fin n)) := a.image (· - 1)

private theorem mem_next {n} [NeZero n] (a : Finset (Fin n)) (x : Fin n) :
    x ∈ nextSet a ↔ x-1 ∈ a := by
  simp only [nextSet, mem_image]
  constructor
  · rintro ⟨j,h,rfl⟩; simpa using h
  · intro h; exact ⟨x-1,h,sub_add_cancel _ _⟩

private theorem mem_prev {n} [NeZero n] (a : Finset (Fin n)) (x : Fin n) :
    x ∈ prevSet a ↔ x+1 ∈ a := by
  simp only [prevSet, mem_image]
  constructor
  · rintro ⟨j,h,rfl⟩; simpa using h
  · intro h; exact ⟨x+1,h,add_sub_cancel_right _ _⟩

private theorem perimeter {n} [NeZero n] (s : Finset (Fin n)) :
    (edgeBoundary s).card ≤ 2*s.card := by
  have hs : edgeBoundary s ⊆ s ∪ prevSet s := by
    intro i hi
    simp only [edgeBoundary,mem_filter,mem_univ,true_and] at hi
    rw [mem_union,mem_prev]
    tauto
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ s.card + (prevSet s).card := card_union_le _ _
    _ ≤ _ := by have h := card_image_le (s:=s) (f:=fun x : Fin n => x-1); dsimp [prevSet]; omega

private theorem adj_perimeter {n} [NeZero n] (x : Fin n) :
    (edgeBoundary {x,x+1}).card ≤ 2 := by
  have hs : edgeBoundary {x,x+1} ⊆ {x-1,x+1} := by
    intro i hi
    simp only [edgeBoundary,mem_filter,mem_univ,true_and,mem_insert,mem_singleton] at hi
    simp only [mem_insert,mem_singleton]
    by_cases h : i+1=x
    · exact Or.inl (eq_sub_of_add_eq h)
    · by_cases h' : i=x+1
      · exact Or.inr h'
      · exfalso
        apply hi
        constructor
        · rintro (rfl|z); exact Or.inr rfl; contradiction
        · rintro (z|z); contradiction; exact Or.inl (add_right_cancel z)
  exact (card_le_card hs).trans card_le_two

private theorem cut_hit {n} [NeZero n] {a s : Finset (Fin n)} (ha : a.card = 2)
    (hs : s.card = 2) (hit : ∃ v ∈ s, v ∈ a ∪ nextSet a) :
    admitted a 4 s := by
  rcases hit with ⟨v,hv,hav⟩
  have near (e : Fin n) (he : e ∈ a) (hend : e ∈ s ∨ e+1 ∈ s) : admitted a 4 s := by
    by_cases hpair : e ∈ s ∧ e+1 ∈ s
    · by_cases hn : e=e+1
      · have one : (1 : Fin n)=0 := by simpa using (add_left_cancel (show e+1=e+0 by simpa using hn.symm))
        have hn1 : n=1 := by have h := congrArg Fin.val one; simp at h; omega
        have hsize := card_le_univ s
        simp [hn1,hs] at hsize
      · have hsub : ({e,e+1}:Finset (Fin n)) ⊆ s := by
          intro v hv
          rcases mem_insert.mp hv with rfl | hv
          · exact hpair.1
          · simpa [mem_singleton.mp hv] using hpair.2
        have heq : ({e,e+1}:Finset (Fin n))=s := eq_of_subset_of_card_le hsub (by simp [hs,hn])
        have hp := adj_perimeter e
        rw [heq] at hp
        unfold admitted; omega
    · have hedge : e ∈ edgeBoundary s := by
        simp only [edgeBoundary,mem_filter,mem_univ,true_and]; tauto
      have hh := card_pos.mpr (show (a ∩ edgeBoundary s).Nonempty from ⟨e,mem_inter.mpr ⟨he,hedge⟩⟩)
      have hp := perimeter s
      unfold admitted; omega
  rcases mem_union.mp hav with h|h
  · exact near v h (Or.inl hv)
  · exact near (v-1) ((mem_next _ _).mp h) (Or.inr (by simpa using hv))

private theorem choose_difference (n : ℕ) (h : 4 ≤ n) :
    n.choose 2 = (n-4).choose 2 + (4*n-10) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 4+j-4=j by omega, show 4+j=j+1+1+1+1 by omega]
  simp only [Nat.choose_succ_succ, Nat.choose_one_right,Nat.choose_zero_right]
  simp only [show Nat.succ 1 = 2 by rfl]
  omega

/-- If two change edges cover four distinct vertices, the number of qualifying
two-vertex flip sets is at least 5n−16. -/
theorem geometric_pairs_lower {n} [NeZero n] (hn : 5 ≤ n) (a : Finset (Fin n))
    (ha : a.card = 2) (hcover : (a ∪ nextSet a).card = 4) :
    5*n-16 ≤ ((univ.powersetCard 2).filter (admitted a 4)).card := by
  let B := a ∪ nextSet a
  let D := Bᶜ
  let P := (univ : Finset (Fin n)).powersetCard 2
  let Q := D.powersetCard 2
  let F := (prevSet a ∪ a) ∪ nextSet a
  let C := Fᶜ
  let adj : Fin n → Finset (Fin n) := fun i => {i,i+1}
  have hD : D.card = n-4 := by
    change Bᶜ.card = n-4
    rw [card_compl]; simp only [Fintype.card_fin]; rw [show B.card=4 from hcover]
  have hQ : Q ⊆ P := powersetCard_mono (subset_univ _)
  have hdiff : (P \ Q).card = 4*n-10 := by
    rw [card_sdiff_of_subset hQ]; dsimp [P,Q]; rw [card_powersetCard,card_powersetCard,hD]
    simp only [card_univ,Fintype.card_fin]; have := choose_difference n (by omega); omega
  have hF : F.card ≤ 6 := by
    have h1 := card_union_le (prevSet a) a
    have h2 := card_union_le (prevSet a ∪ a) (nextSet a)
    have h3 := card_image_le (s:=a) (f:=fun x : Fin n => x-1)
    have h4 := card_image_le (s:=a) (f:=fun x : Fin n => x+1)
    change (prevSet a).card ≤ a.card at h3
    change (nextSet a).card ≤ a.card at h4
    dsimp [F]; omega
  have hC : n-6 ≤ C.card := by simp [C,card_compl]; omega
  have hnz : (1 : Fin n) ≠ 0 := by
    intro he; have hv := congrArg Fin.val he; simp [Nat.mod_eq_of_lt (show 1<n by omega)] at hv
  have hn2 : (1:Fin n)+1 ≠ 0 := by
    intro he; have hv := congrArg Fin.val he
    simp [Fin.val_add,Nat.mod_eq_of_lt (show 1<n by omega),Nat.mod_eq_of_lt (show 2<n by omega)] at hv
  have hi1 (i : Fin n) : i ≠ i+1 := by simpa using (Ne.symm hnz)
  have inj : Function.Injective adj := by
    intro i j eq
    have hi : i ∈ adj j := by rw [←eq]; simp [adj]
    have hj : i+1 ∈ adj j := by rw [←eq]; simp [adj]
    simp only [adj, mem_insert,mem_singleton] at hi hj
    rcases hi with h|h
    · exact h
    · rcases hj with h'|h'
      · have hx : j+(1+1)=j+0 := by rw [←add_assoc,←h,h',add_zero]
        exact False.elim (hn2 (add_left_cancel hx))
      · exact add_right_cancel h'
  have hdisj : Disjoint (P \ Q) (C.image adj) := by
    apply disjoint_left.mpr
    intro s h1 h2
    rcases mem_image.mp h2 with ⟨i,hi,rfl⟩
    apply (mem_sdiff.mp h1).2
    have h := mem_compl.mp hi
    have hbounds : i ∉ prevSet a ∧ i ∉ a ∧ i ∉ nextSet a := by simpa [F,not_or] using h
    apply mem_powersetCard.mpr
    constructor
    · intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact mem_compl.mpr (by simp [B,hbounds])
      · have hv' := mem_singleton.mp hv; subst v
        apply mem_compl.mpr
        rw [mem_union,mem_next,add_sub_cancel_right]
        exact not_or.mpr ⟨fun hi' => hbounds.1 ((mem_prev _ _).mpr hi'),hbounds.2.1⟩
    · simp [adj,hi1]
  have hsub : (P \ Q) ∪ C.image adj ⊆ P.filter (admitted a 4) := by
    intro s hs
    rcases mem_union.mp hs with h|h
    · obtain ⟨hp,hq⟩ := mem_sdiff.mp h
      have hc := (mem_powersetCard.mp hp).2
      have hit : ∃ v ∈ s, v ∈ B := by
        by_contra! hnone
        apply hq
        exact mem_powersetCard.mpr ⟨fun v hv => mem_compl.mpr (hnone v hv),hc⟩
      exact mem_filter.mpr ⟨hp,cut_hit ha hc hit⟩
    · rcases mem_image.mp h with ⟨i,hi,rfl⟩
      have hp := adj_perimeter i
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [adj,hi1]⟩,by
        unfold admitted; change _ + (edgeBoundary {i,i+1}).card ≤ _; omega⟩
  have count := card_le_card hsub
  rw [card_union_of_disjoint hdisj,hdiff,card_image_of_injective _ inj] at count
  change _ ≤ (P.filter (admitted a 4)).card; omega

/-- Two nontrivial constant blocks of length at least two touch four different vertices. -/
private theorem sorted_geometry {n} [NeZero n] (hn : 5 ≤ n) (y : Word n)
    (hw : 2 ≤ weight y) (hz : weight y + 2 ≤ n) :
    (marks (sortedCenter y)).card = 2 ∧
      (marks (sortedCenter y) ∪ nextSet (marks (sortedCenter y))).card = 4 := by
  let w := weight y
  let t : Fin n := ⟨w-1,by dsimp [w]; omega⟩
  let z : Fin n := ⟨n-1,by omega⟩
  have onev : ((1 : Fin n) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (show 1<n by omega)]
  have ht : t.val=w-1 := rfl
  have hz' : z.val=n-1 := rfl
  have htz : t ≠ z := by intro h; have := congrArg Fin.val h; dsimp [t,z,w] at this; omega
  have he : marks (sortedCenter y) = {t,z} := by
    ext i
    simp only [marks,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,sortedCenter,Fin.ext_iff,
      Fin.val_add_eq_ite,onev,ht,hz']
    dsimp [w]
    split_ifs <;> omega
  rw [he]
  have h2 := card_pair htz
  refine ⟨h2,?_⟩
  have tnext : (t+1).val=w := by rw [Fin.val_add_eq_ite,onev,ht]; dsimp [w]; split <;> omega
  have znext : (z+1).val=0 := by rw [Fin.val_add_eq_ite,onev,hz']; split <;> omega
  have hd : Disjoint ({t,z}:Finset (Fin n)) (nextSet {t,z}) := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨j,hj,hji⟩ := mem_image.mp hi'
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      have hval := congrArg Fin.val hji <;> simp only [tnext,znext,ht,hz'] at hval <;> dsimp [w] at * <;> omega
  rw [card_union_of_disjoint hd, nextSet, card_image_of_injective _ (fun _ _ h => add_right_cancel h),h2]

theorem sorted_small_masks_lower {n} [NeZero n] (hn : 5 ≤ n) (y : Word n)
    (hw : 2 ≤ weight y) (hz : weight y + 2 ≤ n) :
    let a := marks (sortedCenter y)
    6*n-15 ≤ ((univ.powersetCard 0).filter (admitted a 4)).card +
      ((univ.powersetCard 1).filter (admitted a 4)).card +
      ((univ.powersetCard 2).filter (admitted a 4)).card := by
  let a := marks (sortedCenter y)
  change 6*n-15 ≤ _ + _ + ((univ.powersetCard 2).filter (admitted a 4)).card
  obtain ⟨h2,hB⟩ := sorted_geometry hn y hw hz
  have h := geometric_pairs_lower hn a h2 hB
  have small (j : ℕ) (hj : j ≤ 1) :
      ((univ.powersetCard j).filter (admitted a 4)).card = n.choose j := by
    have eq : (univ.powersetCard j).filter (admitted a 4) = univ.powersetCard j := by
      apply filter_eq_self.mpr; intro s hs
      have c := (mem_powersetCard.mp hs).2
      have hp := perimeter s
      change a.card=2 at h2
      unfold admitted; omega
    rw [eq,card_powersetCard,card_univ,Fintype.card_fin]
  rw [small 0 (by decide),small 1 (by decide),Nat.choose_one_right,Nat.choose_zero_right]
  omega

/-- An explicit lower bound in Wang's original word count for the sorted center. -/
theorem sorted_volume_lower {n} [NeZero n] (hn : 5 ≤ n) (y : Word n)
    (hw : 2 ≤ weight y) (hz : weight y + 2 ≤ n) :
    6*n-15 ≤ WangEight.Original.volume n 4 2 (sortedCenter y) := by
  rw [volume_four_two]
  exact sorted_small_masks_lower hn y hw hz

/-- A center with four or more cyclic changes has at least two bits of each kind. -/
theorem counts_of_four_changes {n} [NeZero n] (y : Word n) (h : 4 ≤ (marks y).card) :
    2 ≤ weight y ∧ weight y + 2 ≤ n := by
  let onesSet := univ.filter (fun i => y i = 1)
  have boolrel (v w : Fin 2) : (v ≠ w ↔ ¬(v=1 ↔ w=1)) := by
    fin_cases v <;> fin_cases w <;> decide
  have eq1 : edgeBoundary onesSet = marks y := by
    ext i; simp [onesSet,edgeBoundary,marks,boolrel]
  have eq0 : edgeBoundary onesSetᶜ = marks y := by
    ext i; simp [onesSet,edgeBoundary,marks,boolrel]; tauto
  have ho := perimeter onesSet
  have hz := perimeter onesSetᶜ
  rw [eq1] at ho
  rw [eq0,card_compl,Fintype.card_fin] at hz
  change 2 ≤ onesSet.card ∧ onesSet.card+2 ≤ n
  omega

theorem sorted_volume_lower_of_marks {n} [NeZero n] (hn : 5 ≤ n) (y : Word n)
    (h : 4 ≤ (marks y).card) :
    6*n-15 ≤ WangEight.Original.volume n 4 2 (sortedCenter y) :=
  sorted_volume_lower hn y (counts_of_four_changes y h).1 (counts_of_four_changes y h).2

end WangSorting.SortedLower
