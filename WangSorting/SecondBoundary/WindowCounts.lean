import WangSorting.SecondBoundary.Geometry
import WangSorting.SecondBoundary.SwapRows
import WangSorting.SecondBoundary.LowerClassification
import WangSorting.SecondBoundary.MarkedPrefixes

namespace WangSorting.SecondBoundary.WindowCounts

open Finset WangEight.Words WangEight.Cuts _root_.WangSorting.SecondBoundary.Alignment _root_.WangSorting.SecondBoundary.Geometry
open _root_.WangSorting.SecondBoundary.LowerClassification _root_.WangSorting.SecondBoundary.SwapRows _root_.WangSorting.SecondBoundary.WordBridge _root_.WangSorting.SecondBoundary.ListSplit

private theorem decode_window {n} (i j : Fin n) (ord : i<j) :
    decode 0 {i,j} = window (n+1) (i.val+1) (j.val+1) := by
  funext t
  rw [decode_pair 0 i j ord.ne.symm t]
  simp only [singleWord,window]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem exact_two {n l r} (gap : l+2 ≤ r) (bound : r<n+1) :
    jumps (window (n+1) (l+1) r)=2 ∧ window (n+1) (l+1) r 0=0 := by
  let i : Fin n := ⟨l,by omega⟩
  let j : Fin n := ⟨r-1,by omega⟩
  have ord : i<j := by change l<r-1; omega
  have eq := decode_window i j ord
  change decode 0 {i,j} = window (n+1) (l+1) (r-1+1) at eq
  rw [show r-1+1=r by omega] at eq
  rw [←eq]
  refine ⟨?_,rfl⟩
  change (changes (decode 0 {i,j})).card=2
  simp [ord.ne]

private theorem window_injective {n l r u v} (g : l+2≤r) (g' : u+2≤v)
    (er : r<n+1) (ev : v<n+1)
    (eq : window (n+1) (l+1) r = window (n+1) (u+1) v) : l=u ∧ r=v := by
  have inside (j : ℕ) (hj : j<n+1) : (l+1≤j ∧ j<r) ↔ (u+1≤j ∧ j<v) := by
    have he := congrFun eq ⟨j,hj⟩
    simp only [window] at he
    split_ifs at he <;> omega
  have a := (inside (l+1) (by omega)).mp ⟨le_rfl,by omega⟩
  have b := (inside (u+1) (by omega)).mpr ⟨le_rfl,by omega⟩
  have c := (inside (r-1) (by omega)).mp ⟨by omega,by omega⟩
  have e := (inside (v-1) (by omega)).mpr ⟨by omega,by omega⟩
  omega

/-- Identify the literal zero-starting rank-two words in the shell correction
with precisely the nonempty, strictly internal windows of the geometry proof. -/
theorem two_change_canonical (B : ℕ → Bool) (n d : ℕ) :
    boundaryCount (coreWord B (n+1)) 2 (d+1) = (canonical B (n+1) d).card := by
  symm
  apply card_bij (fun e _ => window (n+1) (e.1+1) e.2)
  · rintro ⟨l,r⟩ h
    obtain ⟨s,g,ds⟩ := mem_filter.mp h
    have br := mem_range.mp (mem_product.mp s).2
    change l+2≤r at g
    have hj := exact_two g br
    exact mem_filter.mpr ⟨mem_univ _,hj.1,hj.2,(errors_eq_distance B (n+1) l r).symm.trans ds⟩
  · rintro ⟨l,r⟩ hr ⟨u,v⟩ hv eq
    obtain ⟨s,g,_⟩ := mem_filter.mp hr
    obtain ⟨s',g',_⟩ := mem_filter.mp hv
    obtain ⟨a,b⟩ := window_injective g g' (mem_range.mp (mem_product.mp s).2)
      (mem_range.mp (mem_product.mp s').2) eq
    exact Prod.ext a b
  · intro p hp
    obtain ⟨_,rank,head,dist⟩ := mem_filter.mp hp
    change (changes p).card=2 at rank
    obtain ⟨i,j,ne,edge⟩ := card_eq_two.mp rank
    have sortedCuts : ∃ i j : Fin n, i<j ∧ changes p={i,j} := by
      rcases lt_or_gt_of_ne ne with o|o
      · exact ⟨i,j,o,edge⟩
      · exact ⟨j,i,o,edge.trans (pair_comm _ _)⟩
    obtain ⟨i,j,ord,cuts⟩ := sortedCuts
    have restore :=  decode_changes p
    rw [head,cuts,decode_window _ _ ord] at restore
    use (i.val,j.val+1)
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
      show i.val+2≤j.val+1 by omega,?_⟩,restore⟩
    exact (errors_eq_distance B (n+1) i.val (j.val+1)).trans (restore ▸ dist)

private def toWords (n : ℕ) : (Fin n → Bool) ≃ Word n where
  toFun := bits
  invFun p := fun i => decide (p i=1)
  left_inv x := by funext i; cases he : x i <;> simp [bits,he]
  right_inv p := by
    funext i
    change (if decide (p i=1) then (1:Fin 2) else 0)=p i
    generalize p i=k
    fin_cases k <;> decide

private theorem jumps_congr {n m} (len : n=m) (x : Word n) (y : Word m)
    (eq : ∀ i, x (Fin.cast len.symm i)=y i) :
    WangEight.Original.jumps x = WangEight.Original.jumps y := by
  cases len
  rw [show x=y from funext eq]

private theorem literal_jumps {n} (x : Fin n → Bool) :
    WangEight.Original.jumps (asWord (List.ofFn x)) = jumps (bits x) := by
  rw [WangEight.Original.jumps_eq]
  apply jumps_congr (List.length_ofFn (f:=x))
  intro i
  simp only [asWord,Fin.val_cast,List.getElem_ofFn,bits]

private theorem literal_distance {n} (x B : Fin n → Bool) :
    hammingDist (bits x) (bits B) = hammingDist x B := by
  unfold hammingDist
  apply congrArg Finset.card
  apply filter_congr
  intro i _
  cases hx : x i <;> cases hb : B i <;> simp [bits,hx,hb]

/-- Summing the literal four-change prefix rows over the middle gives
exactly the saturated slab count from the prior duplication injection. -/
theorem four_change_slab {a} (B : Fin (a+1) → Bool) (n d : ℕ) :
    ∑ h ∈ heights n d, boundaryCount (bits B) 4 h = (MarkedPrefixes.literal B n d 4).card := by
  classical
  let F := univ.filter (fun p : Word (a+1) => jumps p=4 ∧ p 0=0)
  have row (h : ℕ) : boundaryCount (bits B) 4 h =
      (F.filter (fun p => hammingDist p (bits B)=h)).card := by
    unfold boundaryCount
    apply congrArg Finset.card
    ext p
    simp [F,and_assoc]
  simp_rw [row]
  rw [sum_card_fiberwise_eq_card_filter]
  symm
  apply card_equiv (toWords (a+1))
  intro x
  have head : (List.ofFn x).head? = some (x 0) := by rw [List.ofFn_succ]; rfl
  have last : (List.ofFn x).getLast? = some (x (Fin.last a)) := by
    rw [List.ofFn_succ']; simp
  have fr : (bits x 0=0) ↔ x 0=false := by cases h : x 0 <;> simp [bits,h]
  have lr : (bits x (Fin.last a)=0) ↔ x (Fin.last a)=false := by
    cases h : x (Fin.last a) <;> simp [bits,h]
  have par := WangEight.Normalization.circular_is_even (bits x)
  rw [WangEight.Normalization.circular_eq_jumps] at par
  have ends (r : jumps (bits x)=4) (f : bits x 0=0) : x (Fin.last a)=false := by
    apply lr.mp
    rw [r,f] at par
    split at par <;> omega
  have mid : hammingDist x B ∈ heights n d ↔ MarkedPrefixes.inSlab (hammingDist x B) n d := by
    simp only [heights,mem_Ioo,MarkedPrefixes.inSlab]
    omega
  change x∈MarkedPrefixes.literal B n d 4 ↔ bits x∈F.filter _
  simp only [MarkedPrefixes.literal,F,mem_filter,mem_univ,true_and,head,last,
    Option.some.injEq,literal_jumps,literal_distance,mid,fr]
  constructor
  · rintro ⟨f,_,r,dist⟩
    exact ⟨⟨r,f⟩,dist⟩
  · rintro ⟨⟨r,f⟩,dist⟩
    exact ⟨f,ends r (fr.mpr f),r,dist⟩

/-- Under the stricter original-word rank-two cap, the lower fee is absent. -/
theorem two_change_inactive {a} (B : Word (a+1)) (n d : ℕ)
    (cap : ∀ p : Word (a+1), jumps p=2 → hammingDist p B≤d) :
    ∑ h ∈ heights n d, boundaryCount B 2 h = 0 := by
  apply sum_eq_zero
  intro h hh
  have lo := (mem_Ioo.mp hh).1
  unfold boundaryCount
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  rintro p _ ⟨r,_,dist⟩
  have := cap p r
  omega

/-- In the doubled word every nonzero fee lies at the first middle height. -/
theorem two_change_slab {a} (B : Word (a+1)) (n d : ℕ)
    (cap : ∀ p : Word (a+1), jumps p=2 → hammingDist p B≤d+1)
    (inside : d+1∈heights n d) :
    ∑ h ∈ heights n d, boundaryCount B 2 h = boundaryCount B 2 (d+1) := by
  apply sum_eq_single (d+1)
  · intro h hh ne
    have lo := (mem_Ioo.mp hh).1
    unfold boundaryCount
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    rintro p _ ⟨r,_,dist⟩
    have := cap p r
    omega
  · exact fun h => (h inside).elim

end WangSorting.SecondBoundary.WindowCounts
