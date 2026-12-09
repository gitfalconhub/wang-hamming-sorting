import WangSorting.FlipDefs
import Mathlib.Tactic

namespace WangSorting.Flips

open Finset

variable {n : Nat} [NeZero n]

def incident (i : Fin n) : Finset (Fin n) := {i, i-1}

def degree (a : Finset (Fin n)) (i : Fin n) : Nat := (a ∩ incident i).card

def afterEdges (a : Finset (Fin n)) : Finset (Fin n) := a.image (·+1)

def highSites (a : Finset (Fin n)) : Finset (Fin n) := a ∩ afterEdges a

def midSites (a : Finset (Fin n)) : Finset (Fin n) := (a ∪ afterEdges a) \ highSites a

private theorem one_nonzero (hn : 5 ≤ n) : (1:Fin n) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at this

theorem site_prev_ne (hn : 5 ≤ n) (x : Fin n) : x ≠ x-1 := by
  intro hx
  have ht : x+0 = x+(-1) := by simpa [sub_eq_add_neg] using hx
  have := add_left_cancel ht
  simpa using (one_nonzero hn) (by simpa using congrArg Neg.neg this.symm)

theorem site_succ_ne (hn : 5 ≤ n) (x : Fin n) : x+1 ≠ x := by
  intro hh
  have h : x+1 = x+0 := by simpa using hh
  exact one_nonzero hn (add_left_cancel h)

theorem site_succ_ne_prev (hn : 5 ≤ n) (x : Fin n) : x+1 ≠ x-1 := by
  intro hh
  have h := congrArg (fun t : Fin n => t+1) hh
  change x+1+1=(x-1)+1 at h
  rw [sub_add_cancel, add_assoc] at h
  have h' : x+(1+1) = x+0 := by simpa only [add_zero] using h
  have h'' := congrArg Fin.val (add_left_cancel h')
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n)] at h''

@[simp] theorem mem_afterEdges (a : Finset (Fin n)) (i : Fin n) :
    i ∈ afterEdges a ↔ i-1 ∈ a := by
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    simpa using hj
  · intro hi
    exact mem_image.mpr ⟨i-1,hi,sub_add_cancel _ _⟩

theorem site_counts (a : Finset (Fin n)) :
    (midSites a).card + 2*(highSites a).card = 2*a.card ∧ (highSites a).card ≤ a.card := by
  have h := card_union_add_card_inter a (afterEdges a)
  have ha : (afterEdges a).card = a.card := card_image_of_injective _ (add_left_injective 1)
  have hs : highSites a ⊆ a ∪ afterEdges a := inter_subset_left.trans subset_union_left
  have hm := card_sdiff_add_card_eq_card hs
  have hhigh := card_le_card (inter_subset_left (s₁ := a) (s₂ := afterEdges a))
  change (a ∪ afterEdges a).card + (highSites a).card = _ at h
  change (midSites a).card + (highSites a).card = _ at hm
  change (highSites a).card ≤ a.card at hhigh
  omega

theorem degree_formula (hn : 5 ≤ n) (a : Finset (Fin n)) (i : Fin n) :
    degree a i = (if i ∈ a then 1 else 0) + (if i-1 ∈ a then 1 else 0) := by
  classical
  have hi := site_prev_ne hn i
  by_cases h1 : i ∈ a <;> by_cases h2 : i-1 ∈ a <;>
    simp [degree,incident,inter_insert_of_mem,inter_insert_of_notMem,h1,h2,hi]

theorem degree_high (hn : 5 ≤ n) (a : Finset (Fin n)) (i : Fin n) :
    degree a i = 2 ↔ i ∈ highSites a := by
  rw [degree_formula hn]
  simp only [highSites, mem_inter, mem_afterEdges]
  split_ifs <;> simp_all

theorem degree_mid (hn : 5 ≤ n) (a : Finset (Fin n)) (i : Fin n) :
    degree a i = 1 ↔ i ∈ midSites a := by
  rw [degree_formula hn]
  simp only [midSites,highSites,mem_sdiff,mem_inter,mem_union,mem_afterEdges]
  split_ifs <;> simp_all

theorem degree_le (hn : 5 ≤ n) (a : Finset (Fin n)) (i : Fin n) : degree a i ≤ 2 := by
  rw [degree_formula hn]; split_ifs <;> decide

theorem boundary_single (hn : 5 ≤ n) (i : Fin n) : edgeBoundary {i} = incident i := by
  ext j
  simp only [edgeBoundary, incident, mem_filter, mem_univ, true_and, mem_singleton, mem_insert]
  have hn1 := site_succ_ne hn j
  have hh : j+1=i ↔ j=i-1 := (eq_sub_iff_add_eq).symm
  grind

theorem incident_size (hn : 5 ≤ n) (i : Fin n) : (incident i).card = 2 := by
  simp [incident, site_prev_ne hn i]

theorem boundary_adjacent (hn : 5 ≤ n) (i : Fin n) :
    edgeBoundary {i,i+1} = {i-1,i+1} := by
  ext j
  simp only [edgeBoundary, mem_filter, mem_univ, true_and, mem_singleton, mem_insert]
  have h0 : j+1=i ↔ j=i-1 := (eq_sub_iff_add_eq).symm
  have h1 : j+1=i+1 ↔ j=i := add_right_cancel_iff
  have h2 := site_succ_ne hn i
  have h3 := site_prev_ne hn i
  have h4 := site_succ_ne_prev hn i
  grind

theorem boundary_adjacent_size (hn : 5 ≤ n) (i : Fin n) :
    (edgeBoundary {i,i+1}).card = 2 := by
  rw [boundary_adjacent hn]
  simp [(site_succ_ne_prev hn i).symm]

theorem boundary_separate {i j : Fin n} (h1 : i+1 ≠ j) (h2 : j+1 ≠ i) (_hne : i ≠ j)
    (hn : 5 ≤ n) : edgeBoundary {i,j} = incident i ∪ incident j := by
  ext p
  simp only [edgeBoundary,incident,mem_filter,mem_univ,true_and,mem_union,mem_insert,mem_singleton]
  have e1 : p+1=i ↔ p=i-1 := (eq_sub_iff_add_eq).symm
  have e2 : p+1=j ↔ p=j-1 := (eq_sub_iff_add_eq).symm
  have e3 := site_succ_ne hn p
  grind

theorem incident_disjoint {i j : Fin n} (h1 : i+1 ≠ j) (h2 : j+1 ≠ i) (hne : i ≠ j) :
    Disjoint (incident i) (incident j) := by
  rw [Finset.disjoint_left]
  intro p
  simp only [incident, mem_insert,mem_singleton]
  have e1 : p+1=i ↔ p=i-1 := (eq_sub_iff_add_eq).symm
  have e2 : p+1=j ↔ p=j-1 := (eq_sub_iff_add_eq).symm
  grind

theorem separate_test (hn : 5 ≤ n) (a : Finset (Fin n)) {i j : Fin n}
    (h1 : i+1 ≠ j) (h2 : j+1 ≠ i) (hne : i ≠ j) :
    admitted a 4 {i,j} ↔ a.card + 4 ≤ 4 + 2*(degree a i + degree a j) := by
  have h := incident_disjoint h1 h2 hne
  have hh : Disjoint (a ∩ incident i) (a ∩ incident j) :=
    h.mono inter_subset_right inter_subset_right
  simp [admitted,boundary_separate h1 h2 hne hn,inter_union_distrib_left,
    card_union_of_disjoint h,card_union_of_disjoint hh,incident_size hn,degree]

end WangSorting.Flips
