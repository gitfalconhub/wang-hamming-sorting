import WangSorting.TraceBridge
import WangSorting.LongRun
import WangSorting.RunProfiles

namespace WangSorting.CoreCertificate

open Finset WangEight.Words WangSorting.Flips WangSorting.TraceBridge WangSorting.RunDifferences

/-- Counting a base-B digit of a sum of unit powers. A base exceeding the total
number of summands prevents every carry, including carries from all lower digits. -/
theorem digit_sum {α : Type*} (s : Finset α) (e : α → Nat) (B p : Nat)
    (hB : s.card < B) : ((∑ i ∈ s, B^(e i)) / B^p) % B =
      (s.filter fun i => e i = p).card := by
  let lo := ∑ i ∈ s, if e i < p then B^(e i) else 0
  let mid := (s.filter fun i => e i = p).card
  let hi := ∑ i ∈ s, if p < e i then B^(e i-(p+1)) else 0
  have pos : 0<B := by omega
  have hmid : mid < B := lt_of_le_of_lt (card_filter_le _ _) hB
  have hlo : lo < B^p := by
    cases p with
    | zero => simp [lo]
    | succ p =>
      have hu : lo ≤ s.card * B^p := by
        dsimp [lo]
        calc
          _ ≤ ∑ _i ∈ s, B^p := by
            apply sum_le_sum
            intro i _
            split_ifs with h
            · exact Nat.pow_le_pow_right pos (by omega)
            · omega
          _ = _ := by simp
      exact hu.trans_lt (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hB (pow_pos pos _))
  have pack : (∑ i ∈ s, B^(e i)) = lo + B^p*(mid+B*hi) := by
    simp only [lo,mid,hi,card_filter,mul_add,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (e i) p with h | h | h
    · simp [h,ne_of_lt h,not_lt_of_ge h.le]
    · simp [h]
    · have he : e i = p + (1 + (e i - (p+1))) := by omega
      simp only [not_lt_of_ge h.le,ne_of_gt h,h,ite_false,ite_true,mul_zero,zero_add]
      nth_rw 1 [he]
      rw [pow_add,pow_add,pow_one]
  rw [pack,Nat.add_mul_div_left _ _ (pow_pos pos _),Nat.div_eq_of_lt hlo,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hmid]

/-- The first state is the previous candidate bit. The two entries are packed
counts for candidates ending in zero or one. -/
def advance (t q : Nat) : List Bool → Nat → Nat → Nat × Nat
  | [], a, b => (a,b)
  | x::xs, a, b => if x then advance t q xs (q*(a+t*b)) (t*a+b)
    else advance t q xs (a+t*b) (q*(t*a+b))

/-- The packed cyclic transfer trace evaluated by two deterministic traversals. -/
def packedTrace (xs : List Bool) (t q : Nat) : Nat :=
  (advance t q xs 1 0).1 + (advance t q xs 0 1).2

private theorem advance_spec (t q : Nat) (xs : List Bool) (a b : Nat) :
    let M := (xs.map fun x => transfer x (t : ℤ) (q : ℤ)).prod
    ((advance t q xs a b).1 : ℤ) = a * M 0 0 + b * M 1 0 ∧
    ((advance t q xs a b).2 : ℤ) = a * M 0 1 + b * M 1 1 := by
  induction xs generalizing a b with
  | nil => simp [advance]
  | cons x xs ih =>
    cases x
    · obtain ⟨h0,h1⟩ := ih (a+t*b) (q*(t*a+b))
      simp only [advance,Bool.false_eq_true,if_false,List.map_cons,List.prod_cons]
      rw [h0,h1]
      constructor <;> simp [Matrix.mul_apply,Fin.sum_univ_two,transfer] <;> ring
    · obtain ⟨h0,h1⟩ := ih (q*(a+t*b)) (t*a+b)
      simp only [advance,if_true,List.map_cons,List.prod_cons]
      rw [h0,h1]
      constructor <;> simp [Matrix.mul_apply,Fin.sum_univ_two,transfer] <;> ring

theorem packed_as_sum (xs : List Bool) [NeZero xs.length] (hn : 0<xs.length) (B w : Nat) :
    packedTrace xs B (B^w) = ∑ x : Word xs.length,
      B^((marks x).card + w * hammingDist x (asWord xs)) := by
  have ht {n} [NeZero n] (y : Word n) (h : 0<n) :
      Matrix.trace (product (B : ℤ) ((B:ℤ)^w) y) =
        ∑ x : Word n, (B:ℤ)^(marks x).card * ((B:ℤ)^w)^(hammingDist x y) := by
    cases n with
    | zero => omega
    | succ n => exact trace_generating _ _ _
  have h := ht (asWord xs) hn
  rw [product_asWord] at h
  have z := (advance_spec B (B^w) xs 1 0).1
  have o := (advance_spec B (B^w) xs 0 1).2
  simp only [Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,add_zero,zero_add,Nat.cast_pow] at z o
  apply Nat.cast_injective (R:=ℤ)
  simp only [packedTrace,Nat.cast_add,z,o, Nat.cast_sum,pow_add,pow_mul,Nat.cast_mul,Nat.cast_pow]
  simpa only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply] using h

private def window (bound : Nat) (f : Nat → Nat) : Nat :=
  ((List.range (bound+1)).map f).sum

private theorem window_eq (bound : Nat) (f : Nat → Nat) :
    window bound f = ∑ i ∈ range (bound+1), f i := by
  unfold window
  generalize bound+1=m
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, sum_range_succ, ih]

/-- Count all words within the radius and cutoff, with independent integer digits
for every joint distance/change count. -/
def volume (xs : List Bool) (k d : Nat) : Nat :=
  let B := 2^(xs.length+1)
  let w := xs.length+k+1
  let total := packedTrace xs B (B^w)
  window k fun j => window d fun r => (total / B^(j+w*r)) % B

theorem volume_eq (xs : List Bool) (hn : 0<xs.length) (k d : Nat) (hk : k%2=0) :
    volume xs k d = WangEight.Original.volume xs.length k d (asWord xs) := by
  let _ : NeZero xs.length := ⟨by omega⟩
  let B := 2^(xs.length+1)
  let w := xs.length+k+1
  let E := fun x : Word xs.length => (marks x).card + w*hammingDist x (asWord xs)
  have hb : (univ : Finset (Word xs.length)).card < B := by
    simp [B, Word,pow_succ]
  have cell (j r : Nat) (hj : j≤k) :
      (packedTrace xs B (B^w) / B^(j+w*r)) % B =
        ∑ x : Word xs.length, if (marks x).card=j ∧ hammingDist x (asWord xs)=r then 1 else 0 := by
    rw [packed_as_sum xs hn, digit_sum univ E B (j+w*r) hb, card_filter]
    apply sum_congr rfl
    intro x _
    have hm : (marks x).card ≤ xs.length := by simpa using card_le_univ (marks x)
    have hw : 0<w := by dsimp [w]; omega
    have hm' : (marks x).card < w := by dsimp [w]; omega
    have hj' : j < w := by dsimp [w]; omega
    have he : E x = j+w*r ↔ (marks x).card=j ∧ hammingDist x (asWord xs)=r := by
      constructor
      · intro he
        change (marks x).card + w*hammingDist x (asWord xs) = j+w*r at he
        have u := congrArg (· % w) he
        have v := congrArg (· / w) he
        simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm',Nat.mod_eq_of_lt hj'] at u
        simp only [Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt hm',Nat.div_eq_of_lt hj',zero_add] at v
        exact ⟨u,v⟩
      · rintro ⟨u,v⟩
        simp [E,u,v]
    simp only [he]
  change (window k fun j => window d fun r => (packedTrace xs B (B^w) / B^(j+w*r)) % B) = _
  simp only [window_eq]
  calc
    _ = ∑ j ∈ range (k+1), ∑ r ∈ range (d+1), ∑ x : Word xs.length,
      if (marks x).card=j ∧ hammingDist x (asWord xs)=r then 1 else 0 := by
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro r _
      exact cell j r (by have := mem_range.mp hj; omega)
    _ = ∑ x : Word xs.length, ∑ j ∈ range (k+1), ∑ r ∈ range (d+1),
      if (marks x).card=j ∧ hammingDist x (asWord xs)=r then 1 else 0 := by
      simp_rw [sum_comm (s:=range (d+1)) (t:=univ)]
      rw [sum_comm]
    _ = _ := by
      unfold WangEight.Original.volume
      rw [card_filter]
      apply sum_congr rfl
      intro x _
      simp only [marks_cutoff x k hk, ite_and]
      simp [sum_ite_irrel]

end WangSorting.CoreCertificate
