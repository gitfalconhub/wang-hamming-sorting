import WangSorting.SecondBoundary.DuplicationHeight

namespace WangSorting.MarkedRuns

open Finset WangEight.Words LongRun
open SecondBoundary.WordBridge SecondBoundary.ListSplit SecondBoundary.OrdinaryGap
open SecondBoundary.ShellCorrections SecondBoundary.LowerClassification SecondBoundary.TripleSorting
open SecondBoundary.DuplicationHeight SecondBoundary.MarkedPrefixes SecondBoundary.Combined
open SecondBoundary.Growth

private theorem weight_is_distance {n} (B : Fin n → Bool) :
    hammingDist (fun _ => (0:Fin 2)) (bits B) = (List.ofFn B).count true := by
  have explicit {k} (x : Fin k → Bool) :
      hammingDist (fun _ => (0:Fin 2)) (bits x) = ∑ i, (if x i then 1 else 0 : ℕ) := by
    simp only [hammingDist,card_filter]
    apply sum_congr rfl
    intro i _
    cases h : x i <;> simp [bits,h]
  rw [explicit]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ]
    have tail := ih (fun i => B i.succ)
    rw [Fin.sum_univ_succ]
    cases B 0 <;> simp [tail]
    omega

private theorem flat_distance {a} (B : Fin (a+1) → Bool) (p : Word (a+1))
    (rank : jumps p=0) (first : p 0=0) :
    hammingDist p (bits B) = (List.ofFn B).count true := by
  have neighbor : ∀ i : Fin a, p i.castSucc=p i.succ := by
    simpa [jumps,card_eq_zero,filter_eq_empty_iff] using rank
  have constant : p=fun _ => 0 := by
    funext i
    induction i using Fin.induction with
    | zero => exact first
    | succ i ih => exact (neighbor i).symm.trans ih
  rw [constant,weight_is_distance]

def pad (xs : List Bool) (M d : ℕ) := gap (xs ++ List.replicate M false) 4 d

def bounded {a} (B : Fin (a+1) → Bool) (H : ℕ) :=
  ∀ p, jumps p ≤ 4 → hammingDist p (bits B) ≤ H

private theorem zero_dist {a} (B : Fin (a+1) → Bool) :
    hammingDist (fun _ => 0) (bits B) = (List.ofFn B).count true :=
  flat_distance B _ (by simp [jumps]) rfl

private theorem weight_le {a} {B : Fin (a+1) → Bool} {H : ℕ} (cap : bounded B H) :
    (List.ofFn B).count true ≤ H := by
  rw [← zero_dist]
  apply cap
  simp [jumps]

private theorem row_second {a} (B : Fin (a+1) → Bool) (p : Word (a+1)) (b h : ℕ) :
    let q := weightAt p (bits B) h
    lower p (b+2) q - 2*lower p (b+1) q + lower p b q =
      if p = (fun _ => 0) ∧ h ≤ (List.ofFn B).count true then
        2*(1+((List.ofFn B).count true:ℤ)-h) else 0 := by
  dsimp only
  have test : jumps p = 0 ∧ p 0 = 0 ↔ p = (fun _ => 0) := by
    constructor
    · rintro ⟨r,f⟩
      have nb : ∀ i : Fin a, p i.castSucc = p i.succ := by
        simpa [jumps,card_eq_zero,filter_eq_empty_iff] using r
      funext i
      induction i using Fin.induction with
      | zero => exact f
      | succ j ih => exact (nb j).symm.trans ih
    · rintro rfl
      simp [jumps]
  simp only [← test]
  generalize eq : weightAt p (bits B) h = q
  have align : jumps p = 0 → p 0 = 0 → q = (h:ℤ)-(List.ofFn B).count true := by
    intro r f
    rw [← eq,weightAt,flat_distance B p r f]
  by_cases neg : q < 0
  · simp only [lower,if_pos neg.le,ne_of_lt neg,false_and,if_false]
    generalize jr : jumps p = r at *
    generalize fb : p 0 = u at *
    match r with
    | 0 =>
      by_cases z : u=0
      · have hq := align rfl z
        rw [if_pos (by exact ⟨⟨rfl,z⟩,by omega⟩)]
        simp [poly,z,hq]
        ring
      · simp [poly,z]; ring
    | 1 | 2 | 3 | 4 =>
      simp [poly]
      all_goals try split
      all_goals ring
    | k+5 => simp [poly]
  · by_cases z : q=0
    · rw [z] at align ⊢
      rw [at_zero,at_zero,at_zero]
      generalize jr : jumps p = r at *
      generalize fb : p 0 = u at *
      by_cases uz : u=0
      · match r with
        | 0 =>
          have hq := align rfl uz
          have hit : h = (List.ofFn B).count true := by omega
          rw [if_pos (by exact ⟨⟨rfl,uz⟩,by omega⟩),hit]
          simp [atZero,uz]
          ring
        | 1 | 2 | 3 | 4 => simp [atZero,uz] <;> ring
        | k+5 => simp [atZero,uz]
      · simp [atZero,uz]
    · rw [if_neg (show ¬ ((jumps p = 0 ∧ p 0 = 0) ∧ h ≤ (List.ofFn B).count true) from by
        rintro ⟨⟨r,f⟩,le⟩
        have := align r f
        omega)]
      simp [lower,show ¬q≤0 by omega]

private theorem lower_second {a} (B : Fin (a+1) → Bool) (b h : ℕ) :
    lowerSum (bits B) (b+2) h - 2*lowerSum (bits B) (b+1) h + lowerSum (bits B) b h =
    if h ≤ (List.ofFn B).count true then 2*(1+((List.ofFn B).count true:ℤ)-h) else 0 := by
  simp only [lowerSum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  rw [sum_congr rfl (fun p _ => row_second B p b h)]
  simp [ite_and]

private theorem vanish {a H} (B : Fin (a+1) → Bool) (b h : ℕ)
    (cap : bounded B H) (above : H<h) : lowerSum (bits B) b h = 0 := by
  apply sum_eq_zero
  intro p _
  by_cases low : jumps p ≤ 4
  · rw [lower,if_neg]
    unfold weightAt
    have := cap p low
    omega
  · rcases lt_trichotomy (weightAt p (bits B) h) 0 with lt|eq|gt
    · exact high_below p b _ lt (by omega)
    · rw [eq,at_zero]
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 5≤jumps p)
      simp [hk,Nat.add_comm 5 k,atZero]
    · simp [lower,not_le_of_gt gt]

private theorem fixed_sum {a H n d} (B : Fin (a+1) → Bool) (b : ℕ)
    (cap : bounded B H) (full : d+H<n) :
    ∑ h ∈ heights n d, lowerSum (bits B) b h =
    ∑ h ∈ Ioc d H, lowerSum (bits B) b h := by
  symm
  apply sum_subset
  · intro i hi
    simp only [heights,mem_Ioo,mem_Ioc] at *
    omega
  · intro i hi outside
    apply vanish B _ _ cap
    simp only [heights,mem_Ioo,mem_Ioc] at *
    omega

private theorem fixed_gap {w z H} (B : Fin (w+z+1) → Bool) (b d : ℕ)
    (wt : (List.ofFn B).count true=w+1) (cap : bounded B H)
    (proper : 2*d<w+z+1+(b+1)) (full : d+H<w+z+1+(b+1)) :
    let C := fun _ : Fin (w+1) => true
    2*pad (List.ofFn B) (b+1) d =
      8*((w+z+1+(b+1)-2*d-1:ℕ):ℤ)*count101 (List.ofFn B) +
      ∑ h ∈ Ioc d H, (lowerSum (bits B) b h - lowerSum (bits C) (b+z) h) := by
  let C := fun _ : Fin (w+1) => true
  have low : bounded C H := by
    intro p _
    have dist := opposite_dist p (bits C)
    have le := weight_le cap
    omega
  have same : sortedWord (List.ofFn B ++ List.replicate (b+1) false) =
      List.ofFn C ++ List.replicate (b+z+1) false := by
    rw [sorted_with_tail,grouped_of_weight B wt,grouped_list,List.append_assoc]
    simp only [List.replicate_append_replicate,C,List.ofFn_const]
    rw [show z+(b+1)=b+z+1 by omega]
  have eq := ordinary_volume_partition (b:=b) B d proper
  have ref := ordinary_volume_partition (b:=b+z) C d (by omega)
  dsimp only at eq ref ⊢
  rw [show w+1+(b+z+1)=w+z+1+(b+1) by omega] at ref
  have per (h : ℕ) : polynomialSum (bits B) b h - polynomialSum (bits C) (b+z) h =
      16*(count101 (List.ofFn B):ℤ) := by
    rw [← grouped_short w z,polynomial_difference B wt]
  have step := sum_congr (s₁:=heights (w+z+1+(b+1)) d) rfl (fun h _ => per h)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,
    show (heights (w+z+1+(b+1)) d).card=w+z+1+(b+1)-2*d-1 by
      simp only [heights,Nat.card_Ioo]; omega] at step
  rw [fixed_sum B b cap full] at eq
  rw [fixed_sum C (b+z) low full] at ref
  rw [pad,gap,same,sum_sub_distrib]
  unfold value
  dsimp only [C] at step ref
  linarith

theorem pad_affine {a H} (B : Fin (a+1) → Bool) (b d : ℕ)
    (positive : 0 < (List.ofFn B).count true) (cap : bounded B H)
    (proper : 2*d<a+1+(b+1)) (full : d+H<a+1+(b+1)) :
    pad (List.ofFn B) (b+3) d - pad (List.ofFn B) (b+2) d =
    pad (List.ofFn B) (b+2) d - pad (List.ofFn B) (b+1) d := by
  generalize wt : (List.ofFn B).count true = t at positive
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  have bounds : w≤a := by
    have := List.count_le_length (l:=List.ofFn B) (a:=true)
    simp only [List.length_ofFn] at this
    omega
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le bounds
  let C := fun _ : Fin (w+1) => true
  let charge := fun j => ∑ h ∈ Ioc d H,
    (lowerSum (bits B) j h - lowerSum (bits C) (j+z) h)
  have constant : charge (b+2) - 2*charge (b+1) + charge b = 0 := by
    simp only [charge,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_eq_zero
    intro h _
    have orig := lower_second B b h
    have ref := lower_second C (b+z) h
    rw [wt] at orig
    rw [show (List.ofFn C).count true=w+1 by simp [C,List.ofFn_const]] at ref
    rw [show b+2+z=b+z+2 by omega, show b+1+z=b+z+1 by omega]
    linarith
  have step (j : ℕ) : 2*pad (List.ofFn B) (b+j+1) d =
      8*((w+z+1+(b+1)-2*d-1:ℕ)+ (j:ℤ))*count101 (List.ofFn B) + charge (b+j) := by
    have law := fixed_gap B (b+j) d wt cap (by omega) (by omega)
    dsimp only at law
    rw [law,show w+z+1+(b+j+1)-2*d-1=w+z+1+(b+1)-2*d-1+j by omega,Nat.cast_add]
  have p0 := step 0
  have p1 := step 1
  have p2 := step 2
  norm_num only [Nat.add_zero,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at p0 p1 p2
  linarith

/-- Lower the start of the exact linear regime from an exterior run of d+1
to the first length above d+H. This works for arbitrary positive-weight cores. -/
theorem step_from_height {a H} (B : Fin (a+1) → Bool) (b d t : ℕ)
    (positive : 0 < (List.ofFn B).count true) (cap : bounded B H)
    (proper : 2*d<a+1+(b+1)) (full : d+H<a+1+(b+1)) (long : d ≤ b+t) :
    pad (List.ofFn B) (b+2) d - pad (List.ofFn B) (b+1) d =
    ∑ j ∈ range d, gap (List.ofFn B ++ List.replicate (b+t+1) false) 2 j := by
  have same (k : ℕ) :
      pad (List.ofFn B) (b+k+2) d - pad (List.ofFn B) (b+k+1) d =
      pad (List.ofFn B) (b+2) d - pad (List.ofFn B) (b+1) d := by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (pad_affine B (b+k) d positive cap (by omega) (by omega)).trans ih
  rw [← same t]
  have law := exact_cutoff_four (List.ofFn B) [] false (b+t+1) d (by omega)
    (by simp only [insertRun,List.append_nil,List.length_append,List.length_replicate,
        List.length_ofFn]; omega)
  simpa only [pad,insertRun,List.append_nil] using law

/-- The width used by the polynomial certificate forces the height cap
by the public Lipschitz bound for linear changes. -/
theorem run_bound {l r} (B : Marked l r) (p E d : ℕ)
    (len : l+(r+1)+1=2*p+E) (radius : d+1=p+E)
    (many : 2*p ≤ jumps (bits (@pack l r B))+2) :
    bounded (@pack l r B) (d+3) := by
  intro y low
  have var := Flips.jumps_le_add_twice_distance (bits (@pack l r B)) (opposite y)
  rw [← WangEight.Original.jumps_eq,← WangEight.Original.jumps_eq,opposite_jumps,
    hammingDist_comm] at var
  have total := opposite_dist y (bits (@pack l r B))
  change _ + _ = l+r+1 at total
  omega

def gain {l r} (B : Marked l r) (d M : ℕ) : ℤ := newGap B M d - oldGap B M d

/-- The gain has zero second difference once the two possible sets of
active heights have both stabilized. No sign hypothesis is needed. -/
theorem gain_affine {l r H} (B : Marked l r) (d M : ℕ)
    (positive : 0 < (oldBits B).count true)
    (cap : bounded (@pack l r B) H) (tail : 0<M)
    (proper : 2*d<l+(r+1)+M) (full : d+H<l+(r+1)+M) :
    gain B d (M+2) - gain B d (M+1) = gain B d (M+1) - gain B d M := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tail.ne'
  have transfer : bounded (@packTwo l r B B.2.1) (H+1) :=
    height_after_duplication B 4 H cap
  have pos : 0 < (newBits B B.2.1).count true := by
    simp only [oldBits,newBits,List.count_append,List.count_cons,List.count_nil] at positive ⊢
    split at positive <;> split <;> first | contradiction | omega
  have before := pad_affine (a:=l+r) (@pack l r B) b d (by rwa [ofFn_pack]) cap proper full
  have after := pad_affine (a:=l+r+1) (@packTwo l r B B.2.1) b d (by rwa [ofFn_packTwo])
    transfer (by omega) (by omega)
  rw [ofFn_pack] at before
  rw [ofFn_packTwo] at after
  unfold gain newGap oldGap
  unfold pad at before after
  linear_combination after - before

/-- At d = p + E - 1 the terminal slope is determined by widths 3 and 4.
The width is the number of exterior zeros minus E. -/
theorem terminal_slope {l r} (B : Marked l r) (p E d t : ℕ)
    (positive : 0 < (oldBits B).count true)
    (len : l+(r+1)+1=2*p+E) (radius : d+1=p+E)
    (many : 2*p ≤ jumps (bits (@pack l r B))+2) :
    gain B d (E+3+t+1) - gain B d (E+3+t) = gain B d (E+4) - gain B d (E+3) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact (gain_affine B d (E+3+t) positive (run_bound B p E d len radius many)
      (by omega) (by omega) (by omega)).trans ih

/-- The numerical hypotheses are the four initial gains and one slope.
This theorem converts them to a lower bound at every proper length. -/
theorem transfer {l r} (B : Marked l r) (p E d : ℕ) (margin : ℤ)
    (positive : 0 < (oldBits B).count true)
    (len : l+(r+1)+1=2*p+E) (radius : d+1=p+E)
    (many : 2*p ≤ jumps (bits (@pack l r B))+2)
    (initial : ∀ m, m ≤ 3 → 0 < E+m → margin ≤ gain B d (E+m))
    (slope : 0 ≤ gain B d (E+4) - gain B d (E+3))
    (M : ℕ) (tail : 0<M) (proper : 2*d<l+(r+1)+M) :
    margin ≤ gain B d M := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases small : M+1 ≤ E+3
    · have h := initial (M+1-E) (by omega) (by omega)
      rwa [show E+(M+1-E)=M+1 by omega] at h
    have step := terminal_slope B p E d (M-(E+3)) positive len radius many
    rw [show E+3+(M-(E+3))=M by omega] at step
    have := ih (by omega) (by omega)
    omega

end WangSorting.MarkedRuns
