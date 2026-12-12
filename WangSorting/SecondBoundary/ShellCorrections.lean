import WangSorting.SecondBoundary.LowRows

namespace WangSorting.SecondBoundary.ShellCorrections

open Finset WangEight.Words _root_.WangSorting.SecondBoundary.WordBridge _root_.WangSorting.SecondBoundary.LowRows

/-- Twice the polynomial extending a positive mixed-tail count, with the
weight in the integers to preserve extrapolation at and outside the endpoints. -/
def poly (rank : ℕ) (first : Fin 2) (M q : ℤ) : ℤ :=
  match rank with
  | 0 => if first=0 then 2*(M-q+1)+(q-1)*(M+1-q)*(M-q)
         else 2*(q+1)+(M-q-1)*(q+1)*q
  | 1 => 2*(1+q*(M-q))
  | 2 => if first=0 then 2*(M+1-q) else 2*(q+1)
  | 3 => 2
  | _ => 0

private theorem twice_choose (n : ℕ) : 2*(n.choose 2 : ℤ) = (n:ℤ)*((n:ℤ)-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show (n+1).choose 2 = n.choose 1+n.choose 2 from Nat.choose_succ_succ n 1]
    simp only [Nat.choose_one_right,Nat.cast_succ,Nat.cast_add]
    nlinarith

theorem poly_mixed (rank : ℕ) (first : Fin 2) (M q : ℕ) (pos : 0<q) (lt : q<M) :
    2*(mixedCount rank first M q:ℤ) = poly rank first M q := by
  match rank with
  | 0 =>
    by_cases z : first=0
    · simp only [mixedCount,poly,if_pos z,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
        Nat.cast_sub (by omega : q≤M),Nat.cast_sub (by omega : 1≤q)]
      have bin := twice_choose (M+1-q)
      rw [Nat.cast_sub (by omega : q ≤ M+1),Nat.cast_add,Nat.cast_one] at bin
      linear_combination (q-1)*bin
    · simp only [mixedCount,poly,if_neg z,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
        Nat.cast_sub (by omega : 1≤M-q),Nat.cast_sub (by omega : q≤M)]
      have bin := twice_choose (q+1)
      rw [Nat.cast_add,Nat.cast_one] at bin
      linear_combination (M-q-1)*bin
  | 1 => simp [mixedCount,poly,Nat.cast_sub lt.le]
  | 2 =>
    by_cases z : first=0 <;> simp [mixedCount,poly,z,Nat.cast_sub (by omega : q≤M+1)]
  | 3 => rfl
  | _+4 => rfl

theorem poly_mirror (rank : ℕ) (first : Fin 2) (M q : ℤ) :
    poly rank (1-first) M (M-q) = poly rank first M q := by
  match rank with
  | 0 | 1 | 2 | 3 => fin_cases first <;> norm_num [poly] <;> ring_nf <;> simp
  | _+4 => rfl

def weightAt {a} (p B : Word (a+1)) (h : ℕ) : ℤ := (h:ℤ)-hammingDist p B

def lower {a} (p : Word (a+1)) (b : ℕ) (q : ℤ) : ℤ :=
  if q≤0 then (if q=0 ∧ budget p (fun _ : Fin (b+1) => 0) ≤ 4 then 2 else 0)
    - poly (jumps p) (p 0) (b+1:ℕ) q else 0

private theorem mirror_poly {a} (p : Word (a+1)) (M q : ℤ) :
    poly (jumps (opposite p)) (opposite p 0) M (M-q) = poly (jumps p) (p 0) M q := by
  rw [opposite_jumps]
  exact poly_mirror _ _ _ _

theorem mirror_weight {a} (p B : Word (a+1)) (b h : ℕ) (range : h ≤ (a+1)+(b+1)) :
    weightAt (opposite p) B (a+1+(b+1)-h) = (b+1:ℕ)-weightAt p B h := by
  unfold weightAt
  have op := opposite_dist p B
  rw [Nat.cast_sub range]
  push_cast
  omega

/-- The exact contribution of one prefix is the unrestricted polynomial
plus independently zero-extended lower endpoint corrections in the two colors. -/
theorem entry_partition {a} (p B : Word (a+1)) (b h : ℕ) :
    2*(tableEntry p B b h:ℤ) =
      poly (jumps p) (p 0) (b+1:ℕ) (weightAt p B h) + lower p b (weightAt p B h) +
        lower (opposite p) b ((b+1:ℕ)-weightAt p B h) := by
  let q := weightAt p B h
  let M : ℤ := (b+1:ℕ)
  have mp : 0<M := by dsimp [M]; omega
  have zz : q=(h:ℤ)-(hammingDist p B:ℤ) := rfl
  change _ = poly _ _ M q + lower p b q + lower (opposite p) b (M-q)
  unfold lower
  change _ = poly _ _ M q + (if q≤0 then (if q=0 ∧ _ then 2 else 0)-poly _ _ M q else 0) +
    (if M-q≤0 then (if M-q=0 ∧ _ then 2 else 0)-poly _ _ M (M-q) else 0)
  rw [mirror_poly]
  unfold tableEntry
  dsimp only
  by_cases lo : h < hammingDist p B
  · rw [if_pos (Or.inl lo),if_pos (by omega : q≤0),if_neg (by omega : ¬(q=0 ∧ _)),
      if_neg (by omega : ¬M-q≤0)]
    simp
  have qa : (h-hammingDist p B:ℕ) = q := by rw [Nat.cast_sub (by omega)]; rfl
  by_cases hi : b+1 < h-hammingDist p B
  · have mq : M<q := by change (b+1:ℕ)<q; omega
    rw [if_pos (Or.inr hi),if_neg (by omega : ¬q≤0),if_pos (by omega : M-q≤0),
      if_neg (by omega : ¬(M-q=0 ∧ _))]
    simp
  rw [if_neg (by omega : ¬(h<hammingDist p B ∨ b+1<h-hammingDist p B))]
  by_cases zero : h-hammingDist p B=0
  · have qz : q=0 := by omega
    rw [if_pos zero,if_pos (by omega : q≤0),if_neg (by omega : ¬M-q≤0),qz]
    simp
  rw [if_neg zero]
  by_cases full : h-hammingDist p B = b+1
  · have qz : M-q=0 := by dsimp [M]; omega
    rw [if_pos full,if_neg (by omega : ¬q≤0),if_pos (by omega : M-q≤0)]
    simp only [qz,true_and]
    split <;> simp
  · have bounds : 0<q ∧ q<M := by dsimp [M]; omega
    rw [if_neg full,if_neg (by omega : ¬q≤0),if_neg (by omega : ¬M-q≤0),add_zero,add_zero,
      poly_mixed _ _ _ _ (by omega) (by omega)]
    rw [qa]

def polynomialSum {a} (B : Word (a+1)) (b h : ℕ) : ℤ :=
  ∑ p : Word (a+1), poly (jumps p) (p 0) (b+1:ℕ) (weightAt p B h)

def lowerSum {a} (B : Word (a+1)) (b h : ℕ) : ℤ :=
  ∑ p : Word (a+1), lower p b (weightAt p B h)

/-- Reflection across the prefix complement involution assembles the two
endpoint terms from the same lower correction, even at a fixed middle height. -/
theorem ordinary_shell_partition {a b} (B : Fin (a+1) → Bool) (h : ℕ)
    (range : h ≤ a+1+(b+1)) :
    let y := asWord (List.ofFn B ++ List.replicate (b+1) false)
    let core := ListSplit.bits B
    2*(shell 4 h y:ℤ) = polynomialSum core b h + lowerSum core b h +
      lowerSum core b (a+1+(b+1)-h) := by
  dsimp only
  rw [ordinary_shell_as_table,Nat.cast_sum,mul_sum]
  rw [sum_congr rfl (fun p _ => entry_partition p _ _ _),sum_add_distrib,sum_add_distrib]
  congr 1
  let e : Word (a+1) ≃ Word (a+1) := ⟨opposite,opposite,mapBits_involutive _,mapBits_involutive _⟩
  let core := ListSplit.bits B
  let f (p : Word (a+1)) := lower p b (weightAt p core (a+1+(b+1)-h))
  calc
    _ = ∑ p : Word (a+1), f (e p) := Finset.sum_congr rfl
      (fun p _ => congrArg (lower (opposite p) b) (mirror_weight p core b h range).symm)
    _ = _ := Equiv.sum_comp e f

/-- At any proper radius the ordinary volume has a polynomial part plus
twice the lower correction. Antipodal pairing deals with the entire moving
middle, including its empty and singleton special cases. -/
theorem ordinary_volume_partition {a b} (B : Fin (a+1) → Bool) (d : ℕ)
    (proper : 2*d < a+1+(b+1)) :
    let xs := List.ofFn B ++ List.replicate (b+1) false
    let n := a+1+(b+1)
    let core := ListSplit.bits B
    4*(WangEight.Original.volume xs.length 4 d (asWord xs):ℤ) +
      (∑ h ∈ heights n d, polynomialSum core b h) +
      2*(∑ h ∈ heights n d, lowerSum core b h) = 2*((eligible n 4).card:ℤ) := by
  let xs := List.ofFn B ++ List.replicate (b+1) false
  let n := a+1+(b+1)
  let core := ListSplit.bits B
  have len : xs.length = n := by simp only [xs,n,List.length_append,List.length_ofFn,List.length_replicate]
  have paired := shell_pairing 4 d (asWord xs) (by omega)
  zify at paired
  rw [congrArg (heights · d) len,congrArg (fun j => (eligible j 4).card) len] at paired
  have per (h) (mem : h ∈ heights n d) :
      2*(shell 4 h (asWord xs):ℤ) =
      polynomialSum core b h + lowerSum core b h + lowerSum core b (n-h) := by
    have upper := (mem_Ioo.mp mem).2
    exact ordinary_shell_partition B h (by omega)
  have sum_id := sum_congr rfl per
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,reflected_sum] at sum_id
  change 4*(WangEight.Original.volume _ 4 d (asWord xs):ℤ) + _ + 2*_ = 2*_
  linarith

end WangSorting.SecondBoundary.ShellCorrections
