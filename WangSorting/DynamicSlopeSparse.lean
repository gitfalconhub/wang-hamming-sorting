import WangSorting.DynamicSlope

namespace WangSorting.DynamicSlope

open Polynomial Finset WangEight.Words LongRun TraceBridge RunDifferences

noncomputable section

private abbrev t : Enumerator := C (X : Polynomial ℤ)
private abbrev q : Enumerator := X

def ordinary (xs : List Bool) : Enumerator :=
  ∑ x : Word xs.length, t^(jumps x) * q^(hammingDist x (asWord xs))

def mats (xs : List Bool) : Matrix (Fin 2) (Fin 2) Enumerator :=
  (xs.map (fun b => transfer b t q)).prod

theorem ordinary_product (xs : List Bool) (h : 0<xs.length) :
    (∑ a : Fin 2, ∑ b : Fin 2, mats xs a b) = (1+t)*ordinary xs := by
  have he {n : Nat} (y : Word n) (hn : 0<n) :
      (∑ a : Fin 2, ∑ b : Fin 2, product t q y a b) =
      (1+t)*∑ x : Word n, t^(jumps x)*q^(hammingDist x y) := by
    cases n with
    | zero => omega
    | succ n => exact entry_sum_generating t q y
  simpa [product_asWord,mats,ordinary] using he (asWord xs) h

theorem ordinary_box (xs : List Bool) (k d : Nat) :
    box k d (ordinary xs) = value xs k d := by
  simp only [ordinary,map_sum,box_term,LongRun.value,WangEight.Original.volume,
    card_filter,Nat.cast_sum,WangEight.Original.jumps_eq]
  apply sum_congr rfl
  intro x _
  split_ifs <;> simp

/-- The single-word extension recurrence uses the ordinary linear cutoff of
either parity, including odd cutoffs. -/
theorem ordinary_value_step (u v : List Bool) (c : Bool) (L k d : Nat)
    (hn : 0 < (insertRun u v c L).length) :
    let V := fun l k d => value (insertRun u v c l) k d
    V (L+2) (k+2) (d+1) - V (L+1) (k+2) (d+1) =
    V (L+1) (k+2) d - V L (k+2) d + V L k d := by
  let W := fun j => insertRun u v c j
  let M := fun j => mats (W j)
  let P := fun j => ordinary (W j)
  have hm (j : Nat) : M j = mats u * (transfer c t q)^j * mats v := by
    simp [M,W,mats,insertRun,mul_assoc]
  have hh : M (L+2) - M (L+1) = q • (M (L+1)-M L) + (q*t^2) • M L := by
    simp only [hm]
    rw [← sub_mul,← mul_sub,LongRun.matrix_recurrence]
    simp only [mul_add,Matrix.mul_smul,add_mul,Matrix.smul_mul,mul_sub,sub_mul]
  let entries := fun (A : Matrix (Fin 2) (Fin 2) Enumerator) => ∑ a, ∑ b, A a b
  have entry (j : Nat) (hj : L≤j) : entries (M j) = (1+t)*P j := by
    apply ordinary_product
    simp [W,insertRun] at hn ⊢
    omega
  have hs := congrArg entries hh
  have sube (A B : Matrix (Fin 2) (Fin 2) Enumerator) : entries (A-B)=entries A-entries B := by
    simp [entries]; abel
  have adde (A B : Matrix (Fin 2) (Fin 2) Enumerator) : entries (A+B)=entries A+entries B := by
    simp [entries]; abel
  have smule (r : Enumerator) (A : Matrix (Fin 2) (Fin 2) Enumerator) :
      entries (r • A)=r*entries A := by simp [entries]; ring
  rw [sube,adde,smule,smule,sube,entry (L+2) (by omega),entry (L+1) (by omega),entry L le_rfl] at hs
  have ne : (1+t : Enumerator) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : Enumerator => (p.coeff 0).coeff 0) h
    norm_num [t] at hc
  have relation : P (L+2)-P (L+1) = q*((P (L+1)-P L)+t^2*P L) := by
    apply mul_left_cancel₀ ne
    linear_combination hs
  have boxed := congrArg (box (k+2) (d+1)) relation
  simp only [map_sub,LongRun.box_shift_q,map_add,LongRun.box_shift_t,P,W,ordinary_box] at boxed
  exact boxed

/-- Duplicating a bit cannot increase a sparse odd-cutoff ball if the candidate
would already be too far after erasing a mismatch from that run. -/
theorem sparse_duplicate (u v : List Bool) (c : Bool) (k d : Nat)
    (hn : 0<(u++v).length)
    (hkeep : k+2+2*d < WangEight.Original.jumps (asWord (u++[c]++v))) :
    value (u++[c,c]++v) (k+2) (d+1) ≤ value (u++[c]++v) (k+2) (d+1) := by
  have relation := ordinary_value_step u v c 0 k d (by simpa [insertRun] using hn)
  change value (u++[c,c]++v) (k+2) (d+1) - value (u++[c]++v) (k+2) (d+1) =
    value (u++[c]++v) (k+2) d - value ((u++[])++v) (k+2) d +
    value ((u++[])++v) k d at relation
  simp only [List.append_nil] at relation
  have keep : value (u++[c]++v) (k+2) d = 0 := by
    unfold value
    exact_mod_cast Flips.volume_zero_of_many_changes _ hkeep
  have drop : value (u++v) k d ≤ value (u++v) (k+2) d := by
    unfold value WangEight.Original.volume
    apply Int.ofNat_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hu,hj,hd⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hu,by omega,hd⟩
  omega

end
end WangSorting.DynamicSlope
