import WangSorting.DynamicSlopeSparse

namespace WangSorting.DynamicSlope

open LongRun WangEight.Words Finset

/-- Alternating list of a prescribed length, with the first symbol selected by b. -/
def zig (b : Bool) : Nat → List Bool
  | 0 => []
  | n+1 => b :: zig (!b) n

@[simp] theorem length_zig (b : Bool) (n : Nat) : (zig b n).length=n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [zig,List.length_cons,ih]

private abbrev jc (xs : List Bool) := WangEight.Original.jumps (asWord xs)

theorem jumps_cons_cons (a b : Bool) (xs : List Bool) :
    jc (a::b::xs) = (if a=b then 0 else 1) + jc (b::xs) := by
  simp only [jc,← WangEight.Original.jumps_eq,List.length_cons,jumps,card_filter]
  rw [Fin.sum_univ_succ]
  congr 1
  · cases a <;> cases b <;> rfl

theorem jumps_duplicate (u v : List Bool) (c : Bool) :
    jc (u++[c,c]++v)=jc (u++[c]++v) := by
  induction u with
  | nil => simp [jumps_cons_cons]
  | cons a u ih =>
    cases u with
    | nil => simp [jumps_cons_cons]
    | cons b u =>
      simp only [List.cons_append] at ih ⊢
      rw [jumps_cons_cons,jumps_cons_cons,ih]

theorem jumps_zig (b : Bool) (n : Nat) : jc (zig b (n+1)) = n := by
  induction n generalizing b with
  | zero => simp [zig,jc,← WangEight.Original.jumps_eq,jumps]
  | succ n ih =>
    change jc (b::(!b)::zig (!(!b)) n) = n+1
    rw [jumps_cons_cons]
    change (if b = !b then 0 else 1) + jc (zig (!b) (n+1)) = n+1
    rw [ih]; cases b <;> simp <;> omega

private theorem duplicate_or_zig (xs : List Bool) :
    (∃ u v c, xs=u++[c,c]++v) ∨ ∃ b, xs=zig b xs.length := by
  induction xs with
  | nil => exact Or.inr ⟨false,rfl⟩
  | cons a xs ih =>
    rcases ih with ⟨u,v,c,h⟩ | ⟨b,h⟩
    · exact Or.inl ⟨a::u,v,c,by simp [h]⟩
    · cases xs with
      | nil => exact Or.inr ⟨a,rfl⟩
      | cons x xs =>
        have hxb : x=b := List.cons.inj h |>.1
        subst x
        by_cases eq : a=b
        · exact Or.inl ⟨[],xs,a,by simp [eq]⟩
        · have ne : (!a)=b := by cases a <;> cases b <;> simp_all
          right
          refine ⟨a,?_⟩
          change a :: b :: xs = a :: zig (!a) (xs.length+1)
          rw [ne]
          exact congrArg (a :: ·) h

/-- At the first feasible radius for cutoff three, any center with 2(r+2)
linear changes is bounded by an alternating center of the minimum length. -/
theorem compress_sparse (xs : List Bool) (r : Nat) (h : jc xs = 2*(r+2)) :
    ∃ b, value xs 3 (r+1) ≤ value (zig b (2*(r+2)+1)) 3 (r+1) := by
  induction xs using (measure List.length).wf.induction with
  | h xs ih =>
    rcases duplicate_or_zig xs with ⟨u,v,c,rfl⟩ | ⟨b,form⟩
    · have hj := jumps_duplicate u v c
      have hshort : (measure (List.length (α:=Bool))).rel (u++[c]++v) (u++[c,c]++v) := by
        change (u++[c]++v).length < (u++[c,c]++v).length
        simp
      have hn : 0<(u++v).length := by
        by_contra! hn
        simp at hn
        obtain ⟨rfl,rfl⟩ := hn
        change jc [c,c] = 2*(r+2) at h
        rw [jumps_cons_cons] at h
        have hz : jc [c]=0 := by simp [jc,← WangEight.Original.jumps_eq,jumps]
        simp [hz] at h
      obtain ⟨b,hb⟩ := ih _ hshort (by omega)
      exact ⟨b,(sparse_duplicate u v c 1 r hn (by change 1+2+2*r < jc (u++[c]++v); omega)).trans hb⟩
    · obtain ⟨n,hn⟩ : ∃ n, xs.length=n+1 := by
        cases xs with
        | nil => simp [jc,← WangEight.Original.jumps_eq,jumps] at h
        | cons a as => exact ⟨as.length,rfl⟩
      rw [hn] at form
      have count := jumps_zig b n
      rw [← form] at count
      exact ⟨b,by rw [form, show n=2*(r+2) by omega]⟩

end WangSorting.DynamicSlope
