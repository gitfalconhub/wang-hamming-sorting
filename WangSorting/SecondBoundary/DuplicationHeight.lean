import WangSorting.SecondBoundary.Growth

namespace WangSorting.SecondBoundary.DuplicationHeight

open Finset WangEight.Words _root_.WangSorting.SecondBoundary.ListSplit _root_.WangSorting.SecondBoundary.MarkedPrefixes
open _root_.WangSorting.SecondBoundary.Combined _root_.WangSorting.SecondBoundary.TripleCharge

private abbrev jumpList (xs : List Bool) := WangEight.Original.jumps (asWord xs)

private theorem head_step (a b : Bool) (v : List Bool) :
    jumpList (a::b::v) = (if a=b then 0 else 1) + jumpList (b::v) :=
  DynamicSlope.jumps_cons_cons a b v

/-- Deleting the bit immediately after the first marked coordinate cannot add a change. -/
theorem delete_jumps (u v : List Bool) (a b : Bool) :
    jumpList (u++a::v) ≤ jumpList (u++a::b::v) := by
  induction u with
  | nil =>
    simp only [List.nil_append]
    cases v with
    | nil =>
      have single : jumpList [a] = 0 := by simp [jumpList,← WangEight.Original.jumps_eq,jumps]
      rw [single]
      omega
    | cons c v =>
      simp only [head_step]
      cases a <;> cases b <;> cases c <;> simp <;> omega
  | cons x u ih =>
    cases u with
    | nil =>
      simp only [List.nil_append] at ih
      simp only [List.cons_append,List.nil_append]
      rw [head_step x a v,head_step x a (b::v)]
      exact Nat.add_le_add_left ih _
    | cons y u =>
      simp only [List.cons_append] at ih ⊢
      rw [head_step x y (u++a::v),head_step x y (u++a::b::v)]
      exact Nat.add_le_add_left ih _

private theorem literal_jumps {n} (x : Fin n → Bool) :
    jumpList (List.ofFn x) = jumps (bits x) := by
  have congruent {n m} (len : n=m) (x : Word n) (y : Word m)
      (eq : ∀ i, x (Fin.cast len.symm i)=y i) :
      WangEight.Original.jumps x = WangEight.Original.jumps y := by
    cases len
    rw [show x=y from funext eq]
  rw [WangEight.Original.jumps_eq]
  apply congruent (List.length_ofFn (f:=x))
  intro i
  simp only [asWord,Fin.val_cast,List.getElem_ofFn,bits]

private theorem literal_distance {n} (x B : Fin n → Bool) :
    hammingDist (bits x) (bits B) = hammingDist x B := by
  unfold hammingDist
  apply congrArg Finset.card
  apply filter_congr
  intro i _
  cases hx : x i <;> cases hb : B i <;> simp [bits,hx,hb]

private theorem any_candidate {l r} (p : Word (l+(r+2))) :
    ∃ (x : Marked l r) (e : Bool), bits (packTwo x e) = p := by
  let f (i : Fin (l+(r+2))) : Bool := decide (p i=1)
  let x : Marked l r := (fun i => f (i.castAdd _), f (Fin.natAdd l 0),
    fun i => f (Fin.natAdd l i.succ.succ))
  let e := f (Fin.natAdd l (Fin.succ 0))
  refine ⟨x,e,?_⟩
  have eq : packTwo x e=f := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [x,packTwo]
    | right j =>
      cases j using Fin.cases with
      | zero => simp [x,packTwo]
      | succ j => cases j using Fin.cases <;> simp [x,e,packTwo]
  rw [eq]
  funext i
  change (if decide (p i=1) then (1:Fin 2) else 0)=p i
  generalize p i=k
  fin_cases k <;> decide

private theorem arbitrary_new_list {l r} (x : Marked l r) (e : Bool) :
    List.ofFn (packTwo x e) = newBits x e := by
  rw [packTwo,List.ofFn_fin_append,List.ofFn_cons,List.ofFn_cons,newBits,List.append_assoc]
  rfl

private theorem marked_jumps {l r} (x : Marked l r) (e : Bool) :
    jumps (bits (pack x)) ≤ jumps (bits (packTwo x e)) := by
  rw [← literal_jumps,← literal_jumps,Growth.ofFn_pack,arbitrary_new_list]
  simpa only [oldBits,newBits,List.append_assoc,List.cons_append,List.nil_append] using
    delete_jumps (List.ofFn x.1) (List.ofFn x.2.2) x.2.1 e

private theorem ham_append {l r} (a b : Fin l → Bool) (c e : Fin r → Bool) :
    hammingDist (Fin.append a c) (Fin.append b e) = hammingDist a b + hammingDist c e := by
  simp [hammingDist,card_filter,Fin.sum_univ_add]

private theorem ham_cons {r} (a b : Bool) (c e : Fin r → Bool) :
    hammingDist (Fin.cons (α := fun _ : Fin (r+1) => Bool) a c) (Fin.cons b e) =
      (if a=b then 0 else 1) + hammingDist c e := by
  simp [hammingDist,card_filter,Fin.sum_univ_succ]

private theorem extra_distance {l r} (x B : Marked l r) (e : Bool) :
    hammingDist (bits (packTwo x e)) (bits (packTwo B B.2.1)) =
      hammingDist (bits (pack x)) (bits (pack B)) + if e=B.2.1 then 0 else 1 := by
  simp only [literal_distance,packTwo,pack,ham_append,ham_cons]
  omega

/-- Duplicating either value increases the maximum candidate mismatch by at most
one, for every change cutoff k and every original cap H. -/
theorem height_after_duplication {l r} (B : Marked l r) (k H : ℕ)
    (old : ∀ p, jumps p ≤ k → hammingDist p (bits (pack B)) ≤ H) :
    ∀ p, jumps p ≤ k → hammingDist p (bits (packTwo B B.2.1)) ≤ H+1 := by
  intro p hp
  obtain ⟨x,e,rfl⟩ := any_candidate p
  have bound := old _ ((marked_jumps x e).trans hp)
  rw [extra_distance]
  split <;> omega

/-- The second-boundary growth bound with its only height test on the old core. -/
theorem singleton_gain_of_old_height {l r} (B : Marked l r) (b m d : ℕ)
    (len : l+(r+1)+(b+1)=2*d+1+m) (height : d+1≤l+(r+1))
    (oldOne : @pack l r B 0=true) (newOne : @packTwo l r B B.2.1 0=true)
    (newEnd : @packTwo l r B B.2.1 (Fin.last (l+r+1))=true)
    (oldMany : 3≤jumps (bits (@pack l r B))) (newMany : 3≤jumps (bits (@packTwo l r B B.2.1)))
    (oldHeight : ∀ p, jumps p≤4 → hammingDist p (bits (@pack l r B)) ≤ d+1) :
    oldGap B (b+1) d + 3*(m:ℤ)*(through (bitAt B) (l+(r+2)) (l+1)).card +
      (triples (bitAt B) (l+(r+2))).card ≤ newGap B (b+1) d :=
  Growth.singleton_gain B b m d len height oldOne newOne newEnd oldMany newMany
    oldHeight (height_after_duplication B 4 (d+1) oldHeight)

private theorem first_same {l r} (B : Marked l r) :
    @packTwo l r B B.2.1 0 = @pack l r B 0 := by
  have eq := Growth.old_entry B (0 : Fin (l+(r+1)))
  have z : skipSite (l+1) (0 : Fin (l+(r+1))).val = (0 : Fin (l+(r+2))).val := by
    simp [skipSite]
  rw [z,Growth.bitAt_get] at eq
  exact eq

private theorem last_same {l r} (B : Marked l r) :
    @packTwo l r B B.2.1 (Fin.last (l+r+1)) = @pack l r B (Fin.last (l+r)) := by
  have oldIdx : (Fin.last (l+r) : Fin (l+(r+1))) = Fin.natAdd l (Fin.last r) := by
    apply Fin.ext
    simp
  have newIdx : (Fin.last (l+r+1) : Fin (l+(r+2))) = Fin.natAdd l (Fin.last (r+1)) := by
    apply Fin.ext
    simp
    omega
  rw [oldIdx,newIdx]
  simp only [packTwo,pack,Fin.append_right,← Fin.succ_last,Fin.cons_succ]

/-- All tests on the two endpoints, the number of changes and the candidate
height can be made on the core before duplication. -/
theorem singleton_gain_from_old_core {l r} (B : Marked l r) (b m d : ℕ)
    (len : l+(r+1)+(b+1)=2*d+1+m) (height : d+1≤l+(r+1))
    (one : @pack l r B 0=true) (last : @pack l r B (Fin.last (l+r))=true)
    (many : 3≤jumps (bits (@pack l r B)))
    (oldHeight : ∀ p, jumps p≤4 → hammingDist p (bits (@pack l r B)) ≤ d+1) :
    oldGap B (b+1) d + 3*(m:ℤ)*(through (bitAt B) (l+(r+2)) (l+1)).card +
      (triples (bitAt B) (l+(r+2))).card ≤ newGap B (b+1) d :=
  singleton_gain_of_old_height B b m d len height one ((first_same B).trans one)
    ((last_same B).trans last) many (many.trans (marked_jumps B B.2.1)) oldHeight

end WangSorting.SecondBoundary.DuplicationHeight
