import WangEight.Original

namespace WangSorting.SecondBoundary.Rigidity

open Finset WangEight.Original

private def selected (n a b : ℕ) := (univ : Finset (Fin n)).filter (fun i => a ≤ i.val ∧ i.val < b)

def flipWindow {n : ℕ} (x : Fin n → Fin 2) (a b : ℕ) (i : Fin n) : Fin 2 :=
  if a ≤ i.val ∧ i.val < b then 1-x i else x i

private def edges {n : ℕ} (x : Fin n → Fin 2) := (univ : Finset (Fin n)).filter
  (fun i => ∃ j : Fin n, j.val=i.val+1 ∧ x i ≠ x j)

private def before (n a : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val+1=a)

private theorem before_small (n a : ℕ) : (before n a).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have h := (mem_filter.mp hi).2
  have g := (mem_filter.mp hj).2
  apply Fin.ext
  change i.val+1=a at h
  change j.val+1=a at g
  omega

/-- Toggling a contiguous interval can create a change only on its two seams. -/
theorem flipWindow_cost {n : ℕ} (x : Fin n → Fin 2) (a b : ℕ) :
    jumps (flipWindow x a b) ≤ jumps x+2 := by
  have sub : edges (flipWindow x a b) ⊆ (edges x ∪ before n a) ∪ before n b := by
    intro i hi
    obtain ⟨j,hj,hne⟩ := (mem_filter.mp hi).2
    by_cases ha : i.val+1=a
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ha⟩))
    by_cases hb : i.val+1=b
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hb⟩)
    apply mem_union_left; apply mem_union_left
    refine mem_filter.mpr ⟨mem_univ _,j,hj,?_⟩
    intro he
    apply hne
    have both : (a ≤ i.val ∧ i.val<b) ↔ (a ≤ j.val ∧ j.val<b) := by omega
    simp only [flipWindow,both,he]
  have c := card_le_card sub
  have a' := card_union_le (edges x) (before n a)
  have b' := card_union_le (edges x ∪ before n a) (before n b)
  change (edges (flipWindow x a b)).card ≤ (edges x).card+2
  have u := before_small n a
  have v := before_small n b
  omega

private theorem other_ne (a : Fin 2) : 1-a ≠ a := by fin_cases a <;> decide

/-- Every selected site which agrees with the center becomes a new mismatch. -/
theorem gain_on_agreeing_window {n : ℕ} (B x : Fin n → Fin 2) (a b : ℕ)
    (agree : ∀ i : Fin n, a ≤ i.val → i.val < b → x i = B i) :
    hammingDist (flipWindow x a b) B = hammingDist x B + (selected n a b).card := by
  let err := (univ : Finset (Fin n)).filter (fun i => x i ≠ B i)
  have eqn : (univ.filter (fun i => flipWindow x a b i ≠ B i)) = err ∪ selected n a b := by
    ext i
    simp only [err,selected,mem_union,mem_filter,mem_univ,true_and]
    by_cases h : a ≤ i.val ∧ i.val < b
    · simp [flipWindow,h,agree i h.1 h.2,other_ne]
    · simp [flipWindow,h]
  have dis : Disjoint err (selected n a b) := by
    apply disjoint_left.mpr
    intro i hi hs
    have h := (mem_filter.mp hs).2
    exact (mem_filter.mp hi).2 (agree i h.1 h.2)
  change (univ.filter _).card = err.card + (selected n a b).card
  rw [eqn,card_union_of_disjoint dis]

/-- A two-change prefix within one mismatch of the cutoff-four maximum has
no two adjacent sites agreeing with the center, including in a marked run. -/
theorem no_adjacent_agreements {n : ℕ} (B x : Fin n → Fin 2) (low : jumps x ≤ 2)
    (near : ∀ z : Fin n → Fin 2, jumps z ≤ 4 → hammingDist z B ≤ hammingDist x B+1)
    (i j : Fin n) (next : j.val=i.val+1) : ¬ (x i=B i ∧ x j=B j) := by
  rintro ⟨hi,hj⟩
  have gain := gain_on_agreeing_window B x i.val (j.val+1) (by
    intro t hl hu
    have h : t.val=i.val ∨ t.val=j.val := by omega
    rcases h with h|h
    · exact Fin.ext h ▸ hi
    · exact Fin.ext h ▸ hj)
  have exactSites : selected n i.val (j.val+1) = {i,j} := by
    ext t
    simp only [selected,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro h
      have q : t.val=i.val ∨ t.val=j.val := by omega
      exact q.imp Fin.ext Fin.ext
    · rintro (rfl|rfl) <;> omega
  have ij : i ≠ j := by intro h; subst j; omega
  rw [exactSites] at gain
  simp [ij] at gain
  have allowed := flipWindow_cost x i.val (j.val+1)
  have bound := near (flipWindow x i.val (j.val+1)) (by omega)
  omega

end WangSorting.SecondBoundary.Rigidity
