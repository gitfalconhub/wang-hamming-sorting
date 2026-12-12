import WangSorting.SecondBoundary.MarkedEdge

namespace WangSorting.SecondBoundary.SwapRows

open Finset WangEight.Words WangEight.Cuts _root_.WangSorting.SecondBoundary.MarkedEdge _root_.WangSorting.SecondBoundary.ShellCorrections

def singleWord {n} (k : Fin 2) (i : Fin n) (t : Fin (n+1)) : Fin 2 :=
  if i.val < t.val then 1-k else k

theorem decode_single {n} (k : Fin 2) (i : Fin n) : decode k {i} = singleWord k i := by
  funext t
  induction t using Fin.induction with
  | zero => simp [singleWord]
  | succ t ih =>
    rw [decode_step,ih]
    simp only [mem_singleton,singleWord,Fin.val_succ,Fin.val_castSucc]
    split_ifs <;> first | rfl | exfalso; omega

/-- Inserting a second change at i complements all entries after i. -/
theorem decode_pair {n} (k : Fin 2) (i j : Fin n) (ne : j≠i) (t : Fin (n+1)) :
    decode k {i,j} t =
      if i.val<t.val then 1-singleWord k j t else singleWord k j t := by
  induction t using Fin.induction with
  | zero => simp [singleWord]
  | succ t ih =>
    rw [decode_step,ih]
    simp only [mem_insert,mem_singleton,singleWord,Fin.val_succ,Fin.val_castSucc]
    simp only [Fin.ext_iff] at ne ⊢
    split_ifs <;> first | rfl | (exfalso; omega)

/-- Every other edge left of the marked transposition contributes +4 for
each initial color, and every edge to the right contributes -4. -/
theorem pair_gain {n} (B : Word (n+1)) (i j : Fin n) (ne : j≠i)
    (left : B i.castSucc=0) (right : B i.succ=1) (b h : ℕ) (k : Fin 2) :
    polyGain B i b h (decode k {i,j}) = if j < i then 4 else -4 := by
  let p := decode k {i,j}
  have rank : jumps p=2 := by
    change (changes (decode k {i,j})).card=2
    simp [ne.symm]
  have first : p 0=k := rfl
  have pl : p i.castSucc=if j < i then 1-k else k := by
    rw [show p i.castSucc= _ from decode_pair k i j ne i.castSucc]
    simp only [singleWord,Fin.val_castSucc,lt_self_iff_false,if_false]
    rfl
  have pr : p i.succ=1-p i.castSucc := by
    change decode k {i,j} i.succ=_
    simp [decode_step,p]
  have H := swap_distance_effect p B i
  simp only [pr,pl,left,right] at H
  change poly (jumps p) (p 0) _ _ - poly (jumps p) (p 0) _ _ = _
  rw [rank,first]
  dsimp only [p] at H ⊢
  fin_cases k <;> by_cases ord : j < i <;> simp [poly,err,ord] at H ⊢ <;> unfold weightAt <;> omega

/-- The two rank-one orientations evaluated on the actual step word. -/
theorem single_gain {n} (B : Word (n+1)) (i : Fin n) (left : B i.castSucc=0)
    (right : B i.succ=1) (b h : ℕ) :
    (∑ k : Fin 2, polyGain B i b h (decode k {i})) =
      8*(2*(hammingDist (decode 0 {i}) B:ℤ) - (n+1:ℕ) + 2) := by
  let z : Word (n+1) := decode 0 {i}
  let o : Word (n+1) := decode 1 {i}
  have op : o=opposite z := by
    funext t
    simp only [o,z,decode_single,singleWord,opposite,mapBits,if_true]
    split <;> decide
  have rz : jumps z=1 := by change (changes (decode 0 {i})).card=1; simp
  have ro : jumps o=1 := by change (changes (decode 1 {i})).card=1; simp
  have bits : z i.castSucc=0 ∧ z i.succ=1 := by
    simp [z,decode_single,singleWord]
  let C := swapAt B i
  have delta : (hammingDist z C:ℤ) = (hammingDist z B:ℤ)+2 := by
    have g := swap_distance_effect z B i
    simp [bits,left,right,err] at g
    dsimp only [C]
    omega
  have oppositeDistance (D : Word (n+1)) : (hammingDist o D:ℤ)=(n+1:ℕ)-(hammingDist z D:ℤ) := by
    have hsum := opposite_dist z D
    rw [←op] at hsum
    omega
  rw [Fin.sum_univ_two]
  change (poly (jumps z) (z 0) _ (weightAt z B h) - poly (jumps z) (z 0) _ (weightAt z C h)) +
    (poly (jumps o) (o 0) _ (weightAt o B h) - poly (jumps o) (o 0) _ (weightAt o C h)) =
    8*(2*(hammingDist z B:ℤ) - (n+1:ℕ)+2)
  rw [rz,ro]
  simp only [poly,weightAt,oppositeDistance,delta]
  ring

private theorem sum_sign {n} (i : Fin n) :
    (∑ j ∈ univ.erase i, (if j < i then (4:ℤ) else -4)) = 4*((i.val:ℤ)-(n-1-i.val:ℕ)) := by
  let D := (univ.erase i : Finset (Fin n))
  have pre : D.filter (· < i) = Iio i := by ext j; simp [D]; omega
  have post : D.filter (fun j => ¬j < i) = Ioi i := by ext j; simp [D]; omega
  have split := sum_filter_add_sum_filter_not D (fun j => j < i) (fun j => if j < i then (4:ℤ) else -4)
  change _ = _ at split
  rw [←split,pre,post]
  have lo : (∑ j ∈ Iio i, (if j < i then (4:ℤ) else -4)) = (Iio i).card*(4:ℤ) := by
    simp [sum_congr rfl (fun j (hj : j∈Iio i) => if_pos (mem_Iio.mp hj))]
  have hi : (∑ j ∈ Ioi i, (if j < i then (4:ℤ) else -4)) = (Ioi i).card*(-4:ℤ) := by
    simp [sum_congr rfl (fun j (hj : j∈Ioi i) => if_neg (not_lt_of_ge (mem_Ioi.mp hj).le))]
  rw [lo,hi,Fin.card_Iio,Fin.card_Ioi]
  have val := i.isLt
  omega

/-- A complete literal-word adjacent-swap identity for the interior polynomial.
The step-word Hamming distance is the ones left of the edge plus zeros right
of it, since the two distinguished sites are 01 in both words. -/
theorem polynomial_swap_distance {n} (B : Word (n+1)) (i : Fin n) (left : B i.castSucc=0)
    (right : B i.succ=1) (b h : ℕ) :
    polynomialSum B b h - polynomialSum (swapAt B i) b h =
      16*((hammingDist (decode 0 {i}) B:ℤ) + i.val + 1 - n) := by
  rw [polynomialSum_swap,sum_add_distrib,single_gain _ _ left right]
  have all (k : Fin 2) : (∑ j ∈ univ.erase i, polyGain B i b h (decode k {i,j})) =
      4*((i.val:ℤ)-(n-1-i.val:ℕ)) := by
    rw [←sum_sign i]
    apply sum_congr rfl
    intro j hj
    exact pair_gain B i j (ne_of_mem_erase hj) left right b h k
  simp only [all,Fin.sum_univ_two,Nat.cast_add,Nat.cast_one]
  have val := i.isLt
  omega

end WangSorting.SecondBoundary.SwapRows
