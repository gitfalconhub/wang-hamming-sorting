import WangSorting.DynamicSlope
import WangSorting.RunReduction

namespace WangSorting.DynamicSlope

open Finset WangEight.Words LongRun

private def ends {n : Nat} (α β : Fin 2) (l u : Nat) (i : Fin n) : Fin 2 :=
  if i.val < l ∨ n ≤ i.val+u then α else β

private theorem ends_jumps {n : Nat} (α β : Fin 2) (l u : Nat) :
    WangEight.Original.jumps (ends (n:=n) α β l u) ≤ 2 := by
  unfold WangEight.Original.jumps
  let S := univ.filter fun i : Fin n => ∃ j : Fin n, j.val=i.val+1 ∧
    ends α β l u i ≠ ends α β l u j
  change S.card ≤ 2
  rw [← card_image_of_injective S Fin.val_injective]
  apply (card_le_card (t:={l-1,n-u-1}) ?_).trans card_le_two
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,hd⟩ := (mem_filter.mp hx).2
  simp only [mem_insert,mem_singleton]
  unfold ends at hd
  split_ifs at hd <;> omega

private theorem ends_dist {n : Nat} (α β : Fin 2) (l u w : Nat) (hlu : l+u<n)
    (_hw : w+u≤n) : hammingDist (ends (n:=n) α β l u)
      (fun i : Fin n => if i.val<w then α else β) ≤ max l w - min l w + u := by
  unfold hammingDist
  let S := univ.filter fun i : Fin n => ends α β l u i ≠ if i.val<w then α else β
  change S.card ≤ _
  rw [← card_image_of_injective S Fin.val_injective]
  have hs : S.image Fin.val ⊆ Ico (min l w) (max l w) ∪ Ico (n-u) n := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have hd := (mem_filter.mp hx).2
    change ends α β l u x ≠ (if x.val<w then α else β) at hd
    simp only [mem_union,mem_Ico]
    unfold ends at hd
    have h := x.isLt
    split_ifs at hd <;> omega
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by simp only [Nat.card_Ico]; omega))

private theorem ends_unique {n : Nat} (α β : Fin 2) (hab : α≠β) (l u p v : Nat)
    (h1 : l+u<n) (h2 : p+v<n)
    (eq : ends (n:=n) α β l u=ends α β p v) : l=p ∧ u=v := by
  have nl : ∀ l u p v, l+u<n → p+v<n →
      ends (n:=n) α β l u=ends α β p v → u≤v := by
    intro l u p v hl hp he
    by_contra! hv
    let i : Fin n := ⟨n-v-1,by omega⟩
    have hh := congrFun he i
    simp only [ends, i] at hh
    split_ifs at hh <;> grind
  have huv := le_antisymm (nl _ _ _ _ h1 h2 eq) (nl _ _ _ _ h2 h1 eq.symm)
  subst v
  have eqp : ∀ l p, l+u<n → p+u<n →
      ends (n:=n) α β l u=ends α β p u → l≤p := by
    intro l p hl hp he
    by_contra! h
    have hh := congrFun he (⟨p,by omega⟩ : Fin n)
    simp only [ends] at hh
    split_ifs at hh <;> grind
  exact ⟨le_antisymm (eqp _ _ h1 h2 eq) (eqp _ _ h2 h1 eq.symm),rfl⟩

/-- Two displacement parameters in the square [0,j]² give distinct words
with at most two linear changes and distance at most j from a two-block center. -/
theorem sorted_square (c : Bool) (w z j : Nat) (hw : j≤w) (hz : j<z) :
    ((j+1:Nat)^2:ℤ) ≤ value (List.replicate w c ++ List.replicate z (!c)) 2 j := by
  let xs := List.replicate w c ++ List.replicate z (!c)
  let n := xs.length
  have hn : n=w+z := by simp [n,xs]
  let α : Fin 2 := if c then 1 else 0
  let β : Fin 2 := if !c then 1 else 0
  have hab : α≠β := by cases c <;> decide
  have center : asWord xs = (fun i : Fin n => if i.val < w then α else β) := by
    funext i
    by_cases hi : i.val<w
    · simp [asWord,xs,List.getElem_append_left (by simpa using hi : i.val < (List.replicate w c).length),hi,α]
    · simp [asWord,xs,List.getElem_append_right (by simpa using Nat.le_of_not_gt hi :
          (List.replicate w c).length ≤ i.val),hi,β]
  let P := Fin (j+1) × Fin (j+1)
  let l (p : P) := w+p.1.val-p.2.val
  let u (p : P) := min p.1.val p.2.val
  let f (p : P) := ends (n:=n) α β (l p) (u p)
  have spec (p : P) : l p+u p<n ∧ w+u p≤n ∧ (max (l p) w-min (l p) w)+u p≤j := by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    dsimp only [l,u]; omega
  have inj : Function.Injective f := by
    intro p t he
    obtain ⟨h1,h2⟩ := ends_unique α β hab _ _ _ _ (spec p).1 (spec t).1 he
    have p1 := p.1.isLt
    have p2 := p.2.isLt
    have t1 := t.1.isLt
    have t2 := t.2.isLt
    dsimp only [l,u] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have subset : univ.image f ⊆ univ.filter (fun x : Word n =>
      WangEight.Original.jumps x ≤ 2 ∧ hammingDist x (asWord xs) ≤ j) := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    apply mem_filter.mpr
    rw [center]
    exact ⟨mem_univ _, ends_jumps _ _ _ _, (ends_dist _ _ _ _ _ (spec p).1 (spec p).2.1).trans (spec p).2.2⟩
  have hc := card_le_card subset
  rw [card_image_of_injective _ inj] at hc
  simp only [P,card_univ,Fintype.card_prod,Fintype.card_fin] at hc
  unfold value
  change ((j+1:Nat)^2:ℤ) ≤ (WangEight.Original.volume n 2 j (asWord xs) : ℤ)
  exact_mod_cast (by simpa only [pow_two,WangEight.Original.volume] using hc :
      (j+1)^2 ≤ WangEight.Original.volume n 2 j (asWord xs))

private theorem value_comm (u v : List Bool) (k d : Nat) (hk : k%2=0) :
    value (u++v) k d = value (v++u) k d := by
  have h := RunReduction.gap_append_comm u v k d hk
  have s : sortedWord (u++v)=sortedWord (v++u) := by simp [sortedWord,Nat.add_comm]
  unfold gap at h
  rw [s] at h
  omega

private theorem at_zero_le_one (xs : List Bool) : value xs 4 0 ≤ 1 := by
  have h : (univ.filter (fun x : Word xs.length =>
      WangEight.Original.jumps x ≤ 4 ∧ hammingDist x (asWord xs) ≤ 0)) ⊆ {asWord xs} := by
    intro x hx
    simpa using (mem_filter.mp hx).2.2
  unfold value WangEight.Original.volume
  exact_mod_cast (card_le_card h).trans_eq (card_singleton _)

private theorem value_two_four (xs : List Bool) (d : Nat) : value xs 2 d ≤ value xs 4 d := by
  unfold value WangEight.Original.volume
  apply Int.ofNat_le.mpr (card_le_card ?_)
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, by have h := (mem_filter.mp hx).2; omega⟩

/-- The increment of a sorted block absorbs at least the sum of the first s
squares whenever that block has length at least s and the other is longer. -/
theorem block_increment (c : Bool) (w z s : Nat) (hw : s≤w) (hz : s<z) :
    (∑ i ∈ range s, ((i:ℤ)+1)^2) ≤
    value (List.replicate (w+1) c ++ List.replicate z (!c)) 4 s -
    value (List.replicate w c ++ List.replicate z (!c)) 4 s := by
  induction s generalizing w with
  | zero =>
    have h := sorted_square c (w+1) z 0 (by omega) hz
    have hm := value_two_four (List.replicate (w+1) c ++ List.replicate z (!c)) 0
    have h1 := at_zero_le_one (List.replicate w c ++ List.replicate z (!c))
    norm_num at h ⊢
    omega
  | succ s ih =>
    obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w≠0)
    have hl := ih w (by omega) (by omega)
    have hsq := sorted_square c w z s (by omega) (by omega)
    have eq := value_step [] (List.replicate z (!c)) c w 2 s (by decide)
      (by simp [insertRun]; omega)
    dsimp only at eq
    norm_num1 at eq
    simp only [insertRun,List.nil_append] at eq
    change _ ≤ value (List.replicate (w+2) c ++ List.replicate z (!c)) 4 (s+1) -
      value (List.replicate (w+1) c ++ List.replicate z (!c)) 4 (s+1)
    rw [sum_range_succ]
    push_cast at hsq
    omega

theorem sorted_increment (B : List Bool) (c : Bool) (s : Nat)
    (hw : s≤B.count c) (hz : s<B.count (!c)) :
    (∑ i ∈ range s, ((i:ℤ)+1)^2) ≤ value (sortedWord (B++[c])) 4 s -
        value (sortedWord B) 4 s := by
  cases c with
  | true => simpa [sortedWord] using block_increment true (B.count true) (B.count false) s hw hz
  | false =>
    have h := block_increment false (B.count false) (B.count true) s hw hz
    rw [value_comm _ _ 4 s (by decide),value_comm (List.replicate (B.count false) false) _ 4 s (by decide)] at h
    simpa [sortedWord] using h

end WangSorting.DynamicSlope
