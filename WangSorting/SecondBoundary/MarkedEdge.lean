import WangSorting.SecondBoundary.ShellCorrections
import WangEight.Cuts

namespace WangSorting.SecondBoundary.MarkedEdge

open Finset WangEight.Words WangEight.Cuts _root_.WangSorting.SecondBoundary.ShellCorrections

/-- For a marked linear edge, sum precisely the one- and two-change words
using that edge. Both first colors and the second edge remain explicit. -/
theorem sum_on_mark {n} (i : Fin n) (f : Word (n+1) → ℤ)
    (miss : ∀ p, i ∉ changes p → f p=0)
    (high : ∀ p, 2<jumps p → f p=0) :
    ∑ p, f p = ∑ k : Fin 2, (f (decode k {i}) +
      ∑ j ∈ univ.erase i, f (decode k {i,j})) := by
  rw [← Equiv.sum_comp (wordEquiv n).symm,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  let g (A : Finset (Fin n)) := f (decode k A)
  change ∑ A, g A = g {i} + ∑ j ∈ univ.erase i, g {i,j}
  let D := (univ.erase i).image (fun j => ({i,j} : Finset (Fin n)))
  have inj : (↑(univ.erase i) : Set (Fin n)).InjOn (fun j => ({i,j} : Finset (Fin n))) := by
    intro u hu v _ e
    change ({i,u}:Finset (Fin n))={i,v} at e
    have member : u∈({i,v}:Finset (Fin n)) := by rw [←e]; simp
    exact (mem_insert.mp member).resolve_left (ne_of_mem_erase hu) |> mem_singleton.mp
  have absent : {i} ∉ D := by
    rintro h
    obtain ⟨j,hj,eq⟩ := mem_image.mp h
    have he : j∈({i}:Finset (Fin n)) := by rw [←eq]; simp
    exact ne_of_mem_erase hj (mem_singleton.mp he)
  have compressed : ∑ A, g A = ∑ A ∈ insert {i} D, g A := by
    symm
    apply sum_subset (subset_univ _)
    intro A _ notHere
    by_cases hi : i∈A
    · by_cases small : A.card≤2
      · have one_or_two : A.card=1 ∨ A.card=2 := by have := card_pos.mpr ⟨i,hi⟩; omega
        exfalso
        apply notHere
        rcases one_or_two with h|h
        · obtain ⟨u,rfl⟩ := card_eq_one.mp h
          have := mem_singleton.mp hi
          subst u
          exact mem_insert_self _ _
        · have left : (A.erase i).card=1 := by have := card_erase_add_one hi; omega
          obtain ⟨j,hj⟩ := card_eq_one.mp left
          have present : j ∈ A.erase i := by simp [hj]
          apply mem_insert_of_mem
          exact mem_image.mpr ⟨j,mem_erase.mpr ⟨ne_of_mem_erase present,mem_univ _⟩,
            by rw [←hj, insert_erase hi]⟩
      · apply high
        change 2<(changes (decode k A)).card
        rw [changes_decode]; omega
    · apply miss
      rwa [changes_decode]
  rw [compressed,sum_insert absent]
  apply congrArg (g {i}+·)
  exact sum_image inj

def swapAt {n} (B : Word (n+1)) (i : Fin n) : Word (n+1) :=
  B ∘ Equiv.swap i.castSucc i.succ

def err (u v : Fin 2) : ℤ := if u=v then 0 else 1

/-- The effect of an adjacent transposition is entirely at its two positions. -/
theorem swap_distance_effect {n} (p B : Word (n+1)) (i : Fin n) :
    (hammingDist p B:ℤ)-hammingDist p (swapAt B i) =
      err (p i.castSucc) (B i.castSucc) + err (p i.succ) (B i.succ) -
      err (p i.castSucc) (B i.succ) - err (p i.succ) (B i.castSucc) := by
  let dt (j : Fin (n+1)) := err (p j) (B j) - err (p j) (swapAt B i j)
  let E : Finset (Fin (n+1)) := {i.castSucc,i.succ}
  have hd (C : Word (n+1)) : (hammingDist p C:ℤ) = ∑ j, err (p j) (C j) := by
    simp only [hammingDist,card_filter,Nat.cast_sum,err]
    apply sum_congr rfl
    intro j _
    by_cases w : p j=C j <;> simp [w]
  have diff : i.castSucc ≠ i.succ := by intro e; have h := congrArg Fin.val e; simp at h
  have all : (∑ j, dt j) = ∑ j ∈ E, dt j := by
    symm
    apply sum_subset (subset_univ _)
    intro j _ out
    have hj : j ≠ i.castSucc ∧ j ≠ i.succ := by simpa [E,not_or] using out
    simp [dt,swapAt,Equiv.swap_apply_of_ne_of_ne hj.1 hj.2]
  rw [hd,hd,←sum_sub_distrib]
  change (∑ j, dt j) = _
  rw [all]
  simp [E,dt,swapAt,diff]
  ring

def polyGain {n} (B : Word (n+1)) (i : Fin n) (b h : ℕ) (p : Word (n+1)) : ℤ :=
  poly (jumps p) (p 0) (b+1:ℕ) (weightAt p B h) -
    poly (jumps p) (p 0) (b+1:ℕ) (weightAt p (swapAt B i) h)

/-- Ordinary prefix-polynomial difference under a transposition now has
exactly two one-change terms and two terms per other edge. -/
theorem polynomialSum_swap {n} (B : Word (n+1)) (i : Fin n) (b h : ℕ) :
    polynomialSum B b h - polynomialSum (swapAt B i) b h =
      ∑ k : Fin 2, (polyGain B i b h (decode k {i}) +
        ∑ j ∈ univ.erase i, polyGain B i b h (decode k {i,j})) := by
  rw [polynomialSum,polynomialSum,←sum_sub_distrib]
  apply sum_on_mark
  · intro p hi
    have same : p i.castSucc = p i.succ := by simpa [changes] using hi
    have hd := swap_distance_effect p B i
    rw [same] at hd
    have eq : hammingDist p B=hammingDist p (swapAt B i) := by omega
    simp [weightAt,eq]
  · intro p high
    change poly (jumps p) _ _ _ - poly (jumps p) _ _ _=0
    obtain ⟨k,jk⟩ := Nat.exists_eq_add_of_le (show 3≤jumps p by omega)
    rw [jk,Nat.add_comm 3 k]
    cases k <;> rfl

end WangSorting.SecondBoundary.MarkedEdge
