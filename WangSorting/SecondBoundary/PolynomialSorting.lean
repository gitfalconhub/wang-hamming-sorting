import WangSorting.SecondBoundary.SwapRows
import WangSorting.SecondBoundary.TripleSorting

namespace WangSorting.SecondBoundary.PolynomialSorting

open Finset WangEight.Words _root_.WangSorting.SecondBoundary.ShellCorrections _root_.WangSorting.SecondBoundary.MarkedEdge
  SwapRows TripleSorting ListSplit

def listP (b h : ℕ) : List Bool → ℤ
  | [] => 0
  | v::xs => polynomialSum (asWord (v::xs)) b h

private def atLen {n} (xs : List Bool) (len : xs.length = n) : Word n :=
  fun i => if xs[i.val]'(by omega) then 1 else 0

private theorem listP_len {n} (b h : ℕ) (xs : List Bool) (len : xs.length=n+1) :
    listP b h xs=polynomialSum (atLen xs len) b h := by
  cases xs with
  | nil => simp at len
  | cons x xs =>
    have e : xs.length=n := by simpa using len
    subst n
    rfl

theorem listP_ofFn {a} (B : Fin (a+1) → Bool) (b h : ℕ) :
    listP b h (List.ofFn B) = polynomialSum (bits B) b h := by
  rw [listP_len _ _ _ (List.length_ofFn (f:=B))]
  congr 1
  funext i
  simp only [atLen,bits,List.getElem_ofFn]

private def center (l r : List Bool) (u v : Bool) :
    Fin ((l.length+1)+(r.length+1)) → Bool :=
  Fin.append (Fin.snoc (fun i : Fin l.length => l[i.val]) u)
    (Fin.cons v (fun j : Fin r.length => r[j.val]))

private theorem center_to_list (l r : List Bool) (u v : Bool) :
    List.ofFn (center l r u v) = l++u::v::r := by
  rw [center,List.ofFn_fin_append,List.ofFn_cons,List.ofFn_succ']
  simp only [Fin.snoc_castSucc,Fin.snoc_last,List.ofFn_getElem,List.concat_eq_append,
    List.append_assoc,List.singleton_append]

private def edge (l r : List Bool) : Fin ((l.length+1)+r.length) := ⟨l.length,by omega⟩

private theorem left_edge (l r : List Bool) :
    (edge l r).castSucc = Fin.castAdd (r.length+1) (Fin.last l.length) := rfl

private theorem right_edge (l r : List Bool) :
    (edge l r).succ = Fin.natAdd (l.length+1) (0 : Fin (r.length+1)) := by
  apply Fin.ext
  simp [edge]

private theorem local_bits (l r : List Bool) :
    bits (center l r false true) (edge l r).castSucc=0 ∧
    bits (center l r false true) (edge l r).succ=1 := by
  rw [left_edge,right_edge]
  simp [bits,center]

private theorem swaps (l r : List Bool) :
    swapAt (bits (center l r false true)) (edge l r) = bits (center l r true false) := by
  funext t
  unfold swapAt
  simp only [Function.comp_apply]
  by_cases L : t = (edge l r).castSucc
  · subst t
    rw [Equiv.swap_apply_left,right_edge,left_edge]
    simp [bits,center]
  by_cases R : t = (edge l r).succ
  · subst t
    rw [Equiv.swap_apply_right,left_edge,right_edge]
    simp [bits,center]
  rw [Equiv.swap_apply_of_ne_of_ne L R]
  induction t using Fin.addCases (m:=l.length+1) (n:=r.length+1) with
  | left t =>
    induction t using Fin.lastCases with
    | last => exact (L (left_edge l r).symm).elim
    | cast t => simp [bits,center]
  | right t =>
    induction t using Fin.cases with
    | zero => exact (R (right_edge l r).symm).elim
    | succ t => simp [bits,center]

private theorem countVal (xs : List Bool) (x : Bool) :
    (∑ i : Fin xs.length, if xs[i.val]=x then 1 else 0) = xs.count x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    let f (i : Fin (xs.length+1)) : ℕ := if (a::xs)[i.val]=x then 1 else 0
    change (∑ i, f i)=_
    rw [Fin.sum_univ_succ f]
    dsimp only [f]
    change (if a=x then 1 else 0) + (∑ i : Fin xs.length, if xs[i.val]=x then 1 else 0) = _
    rw [ih]
    cases a <;> cases x <;> simp [Nat.add_comm]

private theorem step_distance (l r : List Bool) :
    hammingDist (WangEight.Cuts.decode 0 {edge l r}) (bits (center l r false true)) =
      l.count true + r.count false := by
  rw [decode_single]
  unfold hammingDist
  rw [card_filter]
  let f (i : Fin ((l.length+1)+(r.length+1))) : ℕ :=
    if singleWord 0 (edge l r) i ≠ bits (center l r false true) i then 1 else 0
  change (∑ i, f i)=_
  rw [Fin.sum_univ_add f,Fin.sum_univ_castSucc (fun j => f (Fin.castAdd (r.length+1) j)),
    Fin.sum_univ_succ (fun j => f (Fin.natAdd (l.length+1) j))]
  dsimp only [f]
  simp only [singleWord,edge,Fin.val_castAdd,Fin.val_castSucc,Fin.val_last,Fin.val_natAdd,
    Fin.val_succ,Fin.val_zero,bits,center,Fin.append_left,Fin.append_right,
    Fin.snoc_castSucc,Fin.snoc_last,Fin.cons_zero,Fin.cons_succ]
  rw [←countVal l true,←countVal r false]
  have left (i : Fin l.length) : ¬ l.length < i.val := by omega
  have right (i : Fin r.length) : l.length < l.length+1+(i.val+1) := by omega
  simp [left,right]

theorem listP_swap (l r : List Bool) (b h : ℕ) :
    listP b h (l++false::true::r)-listP b h (l++true::false::r) =
      16*((l.count true:ℤ)-r.count true) := by
  rw [←center_to_list l r false true,←center_to_list l r true false,
    listP_ofFn,listP_ofFn,←swaps]
  have identity := polynomial_swap_distance (bits (center l r false true)) (edge l r)
    (local_bits l r).1 (local_bits l r).2 b h
  rw [step_distance] at identity
  rw [identity]
  have counts := word_length_counts r
  change 16*((l.count true + r.count false : ℕ)+(l.length:ℤ)+1-((l.length+1+r.length:ℕ):ℤ)) = _
  push_cast
  omega

theorem listP_grouped (xs : List Bool) (b h : ℕ) :
    listP b h xs-listP b h (sortedWord xs)=16*(count101 xs:ℤ) :=
  swap_to_grouped (listP b h) (fun l r => listP_swap l r b h) xs

end WangSorting.SecondBoundary.PolynomialSorting
