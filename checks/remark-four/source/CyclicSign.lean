import CyclicTerms

/-! The induction on the number of ordinary and flagged slots.
A flag prefix followed by an arbitrary ordinary suffix represents a cyclic
list with a single consecutive flag set. Zero lengths require no exceptions. -/
noncomputable section
namespace Wang.CyclicSign
open Wang.LaurentSign Wang.SeriesWeights Wang.TerminalFold Wang.CyclicTerms
  WangSorting.JointWeights
set_option maxHeartbeats 5000000

def Allowed (δ : ℕ) (W : Wt) := Good (Pos 0) (if δ%2=1 then 1 else 2) W
def ix (m : ℕ) (f l : List ℕ) := (f.sum:ℤ)+l.sum-m

/-- The measure is twice the total slot count plus the number of flags. -/
def Stage (q : ℕ) := ∀ (f l : List ℕ) (m d e δ : ℕ) (W : Wt),
    3*f.length + 2*l.length ≤ q →
    f.length+l.length=m+d → d%2=0 →
    m+f.length=2*e+δ → f.length ≤ e+δ/2 → 1 ≤ δ →
    Allowed δ W → Pos (ix m f l) (G W e m f l)

theorem cost {q : ℕ} (ih : Stage q) (f l : List ℕ) (m d e δ : ℕ) (W : Wt)
    (hq : 3*f.length+2*l.length ≤ q) (hr : f.length+l.length=m+d)
    (hd : d%2=0) (hm : m+f.length+2=2*e+δ)
    (hc : f.length+1 ≤ e+δ/2) (hδ : 1≤δ) (hw : Allowed δ W) :
    Pos (ix m f l) (J W e m f l) := by
  cases e with
  | zero =>
    rw [J,take_X_zero]
    exact Band.zero _
  | succ e =>
    rw [J,take_X]
    exact ih f l m d e δ W hq hr hd (by omega) (by omega) hδ hw

theorem terminal_step {q : ℕ} (ih : Stage q) (f l : List ℕ) (m d e δ : ℕ) (W : Wt)
    (hq : 3*f.length+2*l.length ≤ q+1) (hr : f.length+l.length=m+d)
    (hd : d%2=0) (hm : m+f.length=2*e+δ)
    (hc : f.length = e+δ/2) (hδ : 1≤δ) (hw : Allowed δ W) (he : 0<e) :
    Pos (ix m f l) (G W e m f l) := by
  let V := if δ%2=1 then alt W else W
  have vg : Good (Pos 0) 2 V := by
    unfold V
    unfold Allowed at hw
    split <;> rename_i hh
    · rw [if_pos hh] at hw
      exact alt_good (fun ha hb => Band.add ha hb) hw
    · rwa [if_neg hh] at hw
  rw [G,← take_terminal W d m δ e f l (by omega)]
  apply terminal one_slot_proved d V vg m e f l hr (by omega)
  intro b hb s hs
  let U := fun j => V (2*j+((e-b)%2))
  have gu : Allowed (δ-δ/2+(e-b)%2) U := by
    have hu : Good (Pos 0) 1 U := stride_good vg _
    unfold Allowed
    split
    · exact hu
    · exact good_two (fun ha hb => Band.add ha hb) hu
  have h := ih [] s (m-b) d ((e-b)/2) (δ-δ/2+(e-b)%2) U
    (by simp only [List.length_nil]; omega) (by simp only [List.length_nil]; omega) hd
    (by simp only [List.length_nil]; omega) (by simp) (by omega) gu
  have hi : ix (m-b) [] s = (s.sum:ℤ)-((m:ℤ)-b) := by simp [ix]; omega
  rw [hi] at h
  exact h

theorem snoc {α : Type*} (l : List α) (h : 0 < l.length) :
    ∃ (a : α) (u : List α), l = u ++ [a] := by
  cases he : l.reverse with
  | nil =>
    have := congrArg List.length he
    simp only [List.length_reverse,List.length_nil] at this
    omega
  | cons a u =>
    refine ⟨a,u.reverse,?_⟩
    simpa using congrArg List.reverse he

theorem high_step {q : ℕ} (ih : Stage q) (f : List ℕ) (i j k : ℕ) (l : List ℕ)
    (m d e δ : ℕ) (W : Wt)
    (hq : 3*f.length+2*(l.length+3) ≤ q+1)
    (hr : f.length+(l.length+3)=m+2+d)
    (hd : d%2=0) (hd2 : 2≤d) (hm : m+2+f.length=2*e+δ)
    (hc : f.length < e+δ/2) (hδ : 1≤δ) (hw : Allowed δ W) :
    Pos (ix (m+2) f ((j+i)::j::k::l)) (G W e (m+2) f ((j+i)::j::k::l)) := by
  have h₁ := ih (f++[j+i]) (k::l) (m+1) d e δ W
    (by simp; omega) (by simp; omega) hd (by simp; omega) (by simp; omega) hδ hw
  have h₂ := ih f ((i+k)::l) (m+2) (d-2) e δ W
    (by simp; omega) (by simp; omega) (by omega) hm (by omega) hδ hw
  have h₃ := cost ih f (0::l) m d e δ W
    (by simp; omega) (by simp; omega) hd (by omega) (by omega) hδ hw
  rw [high_G]
  apply Band.add
  · exact pos_extend (pos_geom j) h₁ (by simp [ix]; omega)
  · apply pos_extend (Band.shift j) _ (show ix (m+2) f ((j+i)::j::k::l) =
      2*(j:ℤ) + ix (m+2) f ((i+k)::l) by simp [ix]; omega)
    exact Band.add h₂ (pos_extend (Band.mul (pos_geom i) (pos_geom k)) h₃ (by simp [ix]; omega))

theorem low_step {q : ℕ} (ih : Stage q) (i j k : ℕ) (l : List ℕ)
    (m d e δ : ℕ) (W : Wt)
    (hq : 2*(l.length+3) ≤ q+1) (hr : l.length+3=m+2+d)
    (hd : d%2=0) (hd2 : 2≤d) (hm : m+2=2*e+δ)
    (hc : 0 < e+δ/2) (hδ : 1≤δ) (hw : Allowed δ W) :
    Pos (ix (m+2) [] (j::(j+i)::(l++[k]))) (G W e (m+2) [] (j::(j+i)::(l++[k]))) := by
  have h₁ := ih [j+i] (l++[k]) (m+1) d e δ W
    (by simp; omega) (by simp; omega) hd (by simp; omega) (by simp; omega) hδ hw
  have h₂ := ih [] ((k+i)::l) (m+2) (d-2) e δ W
    (by simp; omega) (by simp; omega) (by omega) (by simpa using hm) (by simp) hδ hw
  have h₃ := cost ih [] (0::l) m d e δ W
    (by simp; omega) (by simp; omega) hd (by simp; omega) (by simp; omega) hδ hw
  rw [low_G]
  apply Band.add
  · exact pos_extend (pos_geom j) h₁ (by simp [ix]; omega)
  · apply pos_extend (Band.shift j) _ (show ix (m+2) [] (j::(j+i)::(l++[k])) =
      2*(j:ℤ) + ix (m+2) [] ((k+i)::l) by simp [ix]; omega)
    exact Band.add h₂ (pos_extend (Band.mul (pos_geom k) (pos_geom i)) h₃ (by simp [ix]; omega))

theorem mixed_step {q : ℕ} (ih : Stage q) (f : List ℕ) (i j k : ℕ) (l : List ℕ)
    (m d e δ : ℕ) (W : Wt)
    (hq : 3*(f.length+1)+2*(l.length+2) ≤ q+1)
    (hr : f.length+1+(l.length+2)=m+1+d)
    (hd : d%2=0) (hd2 : 2≤d) (hm : m+1+(f.length+1)=2*e+δ)
    (hc : f.length+1 < e+δ/2) (hδ : 1≤δ) (hw : Allowed δ W) :
    Pos (ix (m+1) (f++[k]) (j::(j+i)::l)) (G W e (m+1) (f++[k]) (j::(j+i)::l)) := by
  have h₁ := ih (f++[k]++[j+i]) l m d e δ W
    (by simp; omega) (by simp; omega) hd (by simp; omega) (by simp; omega) hδ hw
  have h₂ := ih (f++[k+i]) l (m+1) (d-2) e δ W
    (by simp; omega) (by simp; omega) (by omega) (by simp; omega) (by simp; omega) hδ hw
  have h₃ := cost ih f (k::0::l) m d e δ W
    (by simp; omega) (by simp; omega) hd (by omega) (by omega) hδ hw
  rw [flag_G]
  apply Band.add
  · exact pos_extend (pos_geom j) h₁ (by simp [ix]; omega)
  · apply pos_extend (Band.shift j) _ (show ix (m+1) (f++[k]) (j::(j+i)::l) =
      2*(j:ℤ) + ix (m+1) (f++[k+i]) l by simp [ix]; omega)
    exact Band.add h₂ (pos_extend (pos_geom i) h₃ (by simp [ix]; omega))


theorem stages (q : ℕ) : Stage q := by
  induction q with
  | zero =>
    intro f l m d e δ W hq hr hd hm hc hδ hw
    omega
  | succ q ih =>
    intro f l m d e δ W hq hr hd hm hc hδ hw
    have hem : e<m := by omega
    by_cases hd0 : d=0
    · have hr' : m=f.length+l.length := by omega
      rw [hr', top_G W e f l (by omega)]
      exact pos_extend (hw.1 e) (pos_prod _) (by simp [ix])
    have hd2 : 2≤d := by omega
    by_cases hone : m=1
    · have he : e=0 := by omega
      rw [he,hone,rank_one_G W f l (by omega)]
      exact pos_extend (hw.1 0) (pos_geom _) (by simp [ix])
    have hm2 : 2≤m := by omega
    by_cases ht : f.length=e+δ/2
    · by_cases he : e=0
      · have hf : 0<f.length := by omega
        let W' := fun _ : ℕ => W 0
        have hw' : Allowed m W' := by
          refine ⟨fun _ => hw.1 0, fun _ => ?_⟩
          dsimp [W']
          rw [sub_self]
          exact Band.zero _
        have h := ih [] (f++l) m d 0 m W'
          (by simp; omega) (by simp; omega) hd (by simp) (by simp) (by omega) hw'
        rw [he,drop_G,at_zero]
        rw [at_zero] at h
        simpa [ix,W'] using h
      exact terminal_step ih f l m d e δ W hq hr hd hm ht hδ hw (by omega)
    have hu : 4≤l.length := by omega
    obtain ⟨a,b,r,hrl⟩ : ∃ a b r, l = a::b::r := by
      cases l with
      | nil => simp at hu
      | cons a l =>
        cases l with
        | nil => simp at hu
        | cons b r => exact ⟨a,b,r,rfl⟩
    subst l
    simp only [List.length_cons] at hq hr hu
    obtain ⟨p,rfl⟩ : ∃ p, m=p+2 := ⟨m-2,by omega⟩
    rcases le_total b a with ha|ha
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
      cases r with
      | nil => simp at hu
      | cons k l =>
        rw [List.length_cons] at hq hr
        exact high_step ih f i b k l p d e δ W hq hr hd hd2 hm (by omega) hδ hw
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
      by_cases hf : f=[]
      · subst f
        obtain ⟨k,l,rfl⟩ := snoc r (by omega)
        simp only [List.length_append,List.length_cons,List.length_nil] at hq hr hm hc ht
        exact low_step ih i a k l p d e δ W (by omega) (by omega) hd hd2
          (by omega) (by omega) hδ hw
      · obtain ⟨k,g,rfl⟩ := snoc f (List.length_pos_iff.mpr hf)
        simp only [List.length_append,List.length_cons,List.length_nil] at hq hr hm hc ht
        exact mixed_step ih g i a k r (p+1) d e δ W hq hr hd hd2 hm (by omega) hδ hw

/-- Weighted positivity for consecutive flags, arbitrary natural slot lengths,
both parities of the surplus, and either orientation of every adjacent pair. -/
theorem cyclic_positivity (f l : List ℕ) (m d e δ : ℕ) (W : Wt)
    (hr : f.length+l.length=m+d) (hd : d%2=0)
    (hm : m+f.length=2*e+δ) (hc : f.length ≤ e+δ/2)
    (hδ : 1≤δ) (hw : Allowed δ W) :
    Band z v ((f.sum:ℤ)+l.sum-m) (takeW W e (val m f l)) :=
  stages _ f l m d e δ W le_rfl hr hd hm hc hδ hw

#print axioms stages
#print axioms cyclic_positivity
#print axioms terminal_step
#print axioms high_step
#print axioms low_step
#print axioms mixed_step
end Wang.CyclicSign
