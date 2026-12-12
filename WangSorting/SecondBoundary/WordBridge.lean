import WangSorting.LongRun

namespace WangSorting.SecondBoundary.WordBridge

open Finset WangEight.Words

/-- Literal linear-cutoff candidates; the choice of center enters only through distance. -/
def eligible (n k : ℕ) := univ.filter fun x : Word n => WangEight.Original.jumps x ≤ k

def shell {n} (k h : ℕ) (y : Word n) :=
  ((eligible n k).filter fun x => hammingDist x y = h).card

def heights (n d : ℕ) := Ioo d (n-d)

theorem shell_pairing {n} (k d : ℕ) (y : Word n) (proper : 2*d<n) :
    2*WangEight.Original.volume n k d y + ∑ h ∈ heights n d, shell k h y = (eligible n k).card := by
  let E := eligible n k
  let near := E.filter fun x => hammingDist x y ≤ d
  let tail := E.filter fun x => ¬ hammingDist x y ≤ d
  have total := card_filter_add_card_filter_not (s:=E) (fun x => hammingDist x y ≤ d)
  change near.card + tail.card = E.card at total
  have part := card_filter_add_card_filter_not (s:=tail) (fun x => hammingDist x y + d < n)
  have close : near.card = WangEight.Original.volume n k d y := by simp [near,E,eligible,WangEight.Original.volume,filter_filter]
  have mid : ∑ h ∈ heights n d, shell k h y = (tail.filter (fun x => hammingDist x y+d<n)).card := by
    rw [show (∑ h ∈ heights n d, shell k h y) = _ from
      sum_card_fiberwise_eq_card_filter (eligible n k) (heights n d) (fun x => hammingDist x y)]
    congr 1; ext x
    change x ∈ (eligible n k).filter _ ↔ x ∈ ((eligible n k).filter _).filter _
    simp only [mem_filter,heights,mem_Ioo]
    change (_ ∧ d < hammingDist x y ∧ hammingDist x y < n-d) ↔ ((_ ∧ ¬hammingDist x y ≤ d) ∧ hammingDist x y+d<n)
    have bound : n-d+d=n := Nat.sub_add_cancel (by omega)
    constructor
    · rintro ⟨hx,lo,hi⟩; exact ⟨⟨hx,by omega⟩,by omega⟩
    · rintro ⟨⟨hx,lo⟩,hi⟩; exact ⟨hx,by omega,by omega⟩
  have far : (tail.filter (fun x => ¬hammingDist x y+d<n)).card = near.card := by
    symm
    let e : Word n ≃ Word n := ⟨opposite,opposite,mapBits_involutive _,mapBits_involutive _⟩
    apply card_equiv e
    intro x
    change x ∈ near ↔ opposite x ∈ tail.filter _
    have hd := opposite_dist x y
    simp only [near,tail,E,eligible,mem_filter,mem_univ,true_and,←WangEight.Original.jumps_eq,opposite_jumps]
    omega
  rw [←mid,far] at part
  change 2*WangEight.Original.volume n k d y + _ = E.card
  omega

/-- Exact end-to-end comparison with the radius contribution expressed as an
integer sum. The opposite word involution applies for any change cutoff. -/
theorem gap_eq_shell_sum (xs : List Bool) (k d : ℕ) (proper : 2*d<xs.length) :
    2*LongRun.gap xs k d = ∑ h ∈ heights xs.length d,
      ((shell k h (asWord xs) : ℤ) - shell k h (asWord (sortedWord xs))) := by
  have hl : (sortedWord xs).length = xs.length := by
    rw [word_length_counts (sortedWord xs),count_sorted_false,count_sorted_true,←word_length_counts]
  have a := shell_pairing k d (asWord xs) proper
  have b := shell_pairing k d (asWord (sortedWord xs)) (by omega)
  zify at a b
  rw [show heights (sortedWord xs).length d = heights xs.length d from congrArg (heights · d) hl,
      show (eligible (sortedWord xs).length k).card = (eligible xs.length k).card from congrArg (fun q => (eligible q k).card) hl] at b
  rw [sum_sub_distrib]
  unfold LongRun.gap LongRun.value
  linarith

abbrev Blocks (a b : ℕ) := Word (a+1) × Word (b+1)

/-- The two blocks are nonempty but may each be a single bit. -/
def join {a b} : Blocks a b ≃ Word ((a+1)+(b+1)) where
  toFun x := Fin.addCases x.1 x.2
  invFun x := (fun i => x (Fin.castAdd _ i), fun i => x (Fin.natAdd _ i))
  left_inv x := by ext i <;> simp
  right_inv x := by funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

private theorem join_left {a b} (x : Blocks a b) (i : Fin (a+1)) :
    join x (Fin.castAdd (b+1) i) = x.1 i := by simp [join]

private theorem join_right {a b} (x : Blocks a b) (i : Fin (b+1)) :
    join x (Fin.natAdd (a+1) i) = x.2 i := by simp [join]

theorem join_dist {a b} (x y : Blocks a b) :
    hammingDist (join x) (join y) = hammingDist x.1 y.1 + hammingDist x.2 y.2 := by
  simp only [hammingDist,card_filter,Fin.sum_univ_add,join_left,join_right]

private def change (x y : Fin 2) : ℕ := if x ≠ y then 1 else 0

theorem join_jumps {a b} (x : Blocks a b) :
    jumps (join x) = jumps x.1 + jumps x.2 + change (x.1 (Fin.last a)) (x.2 0) := by
  have ll (i : Fin a) : (Fin.castAdd b i.castSucc).castSucc = Fin.castAdd (b+1) i.castSucc := rfl
  have lr (i : Fin a) : (Fin.castAdd b i.castSucc).succ = Fin.castAdd (b+1) i.succ := rfl
  have sl : (Fin.castAdd b (Fin.last a)).castSucc = Fin.castAdd (b+1) (Fin.last a) := rfl
  have sr : (Fin.castAdd b (Fin.last a)).succ = Fin.natAdd (a+1) (0 : Fin (b+1)) := by apply Fin.ext; simp
  have rl (i : Fin b) : (Fin.natAdd (a+1) i).castSucc = Fin.natAdd (a+1) i.castSucc := rfl
  have rr (i : Fin b) : (Fin.natAdd (a+1) i).succ = Fin.natAdd (a+1) i.succ := by apply Fin.ext; simp; omega
  simp only [jumps,card_filter]
  let f (i : Fin ((a+1)+b)) : ℕ := if join x i.castSucc ≠ join x i.succ then 1 else 0
  change (∑ i, f i) = _
  rw [Fin.sum_univ_add f,Fin.sum_univ_castSucc]
  dsimp only [f]
  simp only [ll,lr,sl,sr,rl,rr,join_left,join_right]
  simp [change,Nat.add_right_comm]

/-- The four local contributions to the circular change budget. -/
def budget {a b} (p : Word (a+1)) (s : Word (b+1)) : ℕ :=
  jumps p + jumps s + change (p (Fin.last a)) (s 0) + change (s (Fin.last b)) (p 0)

theorem split_eligibility {a b} (p : Word (a+1)) (s : Word (b+1)) (k : ℕ) (even : k%2=0) :
    WangEight.Original.jumps (join (p,s)) ≤ k ↔ budget p s ≤ k := by
  have hc := WangEight.Normalization.circular_eq_jumps (n:=(a+1)+b) (join (a:=a) (b:=b) (p,s))
  have parity := WangEight.Normalization.circular_is_even (n:=(a+1)+b) (join (a:=a) (b:=b) (p,s))
  have first : join (a:=a) (b:=b) (p,s) 0 = p 0 := join_left (a:=a) (b:=b) (p,s) 0
  have last : join (p,s) (Fin.last ((a+1)+b)) = s (Fin.last b) := by
    have ix : Fin.last ((a+1)+b) = Fin.natAdd (a+1) (Fin.last b) := by apply Fin.ext; simp
    rw [ix,join_right]
  rw [first,last] at hc
  rw [←WangEight.Original.jumps_eq,join_jumps]
  rw [join_jumps] at hc
  change jumps p+jumps s+change (p (Fin.last a)) (s 0) ≤ k ↔ jumps p+jumps s+change (p (Fin.last a)) (s 0)+change (s (Fin.last b)) (p 0) ≤ k
  change WangEight.Normalization.circular _ = jumps p+jumps s+change (p (Fin.last a)) (s 0)+change (s (Fin.last b)) (p 0) at hc
  have fee : change (s (Fin.last b)) (p 0) ≤ 1 := by unfold change; split <;> omega
  omega

/-- Exact count for the tail, for each fixed literal prefix and target shell.
The equality in Nat prevents an underflow at a prefix mismatch above h. -/
def suffixCount {a} (p B : Word (a+1)) (b k h : ℕ) :=
  (univ.filter (fun s : Word (b+1) => budget p s ≤ k ∧
    hammingDist p B + hammingDist s (fun _ => 0) = h)).card

theorem shell_split {a b} (B : Word (a+1)) (k h : ℕ) (even : k%2=0) :
    shell k h (join (B,(fun _ : Fin (b+1) => 0))) = ∑ p : Word (a+1), suffixCount p B b k h := by
  simp only [shell,eligible,filter_filter,card_filter]
  rw [← Equiv.sum_comp join, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  unfold suffixCount
  rw [card_filter]
  apply sum_congr rfl
  intro s _
  simp only [split_eligibility _ _ _ even,join_dist]

/-- Reflection preserves the open middle interval, including the odd midpoint
(empty interval) and the even midpoint (one fixed shell). -/
theorem reflected_sum (n d : ℕ) (C : ℕ → ℤ) :
    ∑ h ∈ heights n d, C (n-h) = ∑ h ∈ heights n d, C h := by
  have inside (a) (ha : a ∈ heights n d) : n-a ∈ heights n d := by
    simp only [heights,mem_Ioo] at ha ⊢
    omega
  have twice (a) (ha : a ∈ heights n d) : n-(n-a) = a := by
    simp only [heights,mem_Ioo] at ha
    omega
  exact sum_nbij' (n-·) (n-·) inside inside twice twice (fun _ _ => rfl)

end WangSorting.SecondBoundary.WordBridge
