import Selections

/-! Realize before-one heights of an ordinary rooted word by an infinite
unit-rise sequence. The sequence stays at the last height after the last
one. No global lower bound on an arbitrary continuation is needed. -/

namespace WangSorting.SiteWord

open WangSorting.WordRoot WangSorting.Selections

/-- Prepend the anchor a and continue constantly once the list ends. -/
def path (a : ℤ) : List ℤ → ℕ → ℤ
  | _, 0 => a
  | [], _+1 => a
  | x :: xs, i+1 => path x xs i

theorem seg_head (H : ℕ → ℤ) (n : ℕ) :
    seg H (n+1) = H 1 :: seg (fun i => H (i+1)) n := by
  induction n with
  | zero => simp [seg]
  | succ n ih => rw [seg,ih,List.cons_append]; rfl

theorem seg_path (xs : List ℤ) (a : ℤ) : seg (path a xs) xs.length = xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,seg_head]
    simp only [path,ih]

theorem mem_seg (H : ℕ → ℤ) (n b : ℕ) (hb : b ∈ Finset.Ico 1 (n+1)) :
    H b ∈ seg H n := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hb
  clear hb
  induction n with
  | zero => omega
  | succ n ih =>
    rw [seg,List.mem_append]
    by_cases he : b = n+1
    · right; simp [he]
    · left; exact ih (by omega)

theorem path_rise (u : List Bool) (a v : ℤ) (hv : v ≤ a+1) :
    ∀ i, path a ((sites u).map (· + v)) (i+1) ≤ path a ((sites u).map (· + v)) i + 1 := by
  induction u generalizing a v with
  | nil => intro i; cases i <;> simp [sites,path]
  | cons b u ih =>
    cases b with
    | false =>
      have hn : ∀ y : ℤ, y + -1 + v = y + (v-1) := by intro y; omega
      simpa only [sites,Bool.false_eq_true,↓reduceIte,List.nil_append,List.map_map,
        Function.comp_def,hn] using ih a (v-1) (by omega)
    | true =>
      have hp : ∀ y : ℤ, y + 1 + v = y + (v+1) := by intro y; omega
      simp only [sites,↓reduceIte,List.singleton_append,List.map_cons,List.map_map,
        Function.comp_def,zero_add,hp]
      intro i
      cases i with
      | zero => simpa only [path] using hv
      | succ i => simpa only [path] using ih v (v+1) (by omega) i

theorem realize (u : List Bool) (r : ℤ)
    (lo : ∀ z ∈ sites (true :: (u ++ [false])), r ≤ z) :
    ∃ H : ℕ → ℤ, H 0 = 0 ∧ (∀ i, H (i+1) ≤ H i + 1) ∧
      Selections.seg H (u.count true) = (sites u).map (· + 1) ∧
      (∀ b ∈ Finset.Ico 1 (u.count true+1), r ≤ H b) := by
  let H := path 0 ((sites u).map (· + 1))
  have hs : seg H (u.count true) = (sites u).map (· + 1) := by
    simpa only [List.length_map,sites_length] using seg_path ((sites u).map (· + 1)) 0
  refine ⟨H,by simp [H,path],path_rise u 0 1 (by decide),hs,?_⟩
  intro b hb
  have hm := mem_seg H _ b hb
  rw [hs] at hm
  apply lo
  rw [sites,sites_append]
  simp [sites,hm]

private theorem seg_shift (n : ℕ) :
    seg (fun i => ((i+1:ℕ):ℤ)) n = (seg (fun i => (i:ℤ)) n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seg,seg,ih]; simp

theorem sorted (w z : ℕ) :
    Selections.seg (fun i => (i:ℤ)) w =
    (sites (List.replicate w true ++ List.replicate z false)).map (· + 1) := by
  induction w with
  | zero =>
    have hz : sites (List.replicate z false) = [] := by
      induction z with
      | zero => rfl
      | succ z ih => simp [List.replicate_succ,sites,ih]
    simp [seg,hz]
  | succ w ih =>
    rw [seg_head,seg_shift,ih,List.replicate_succ,List.cons_append]
    simp [sites]

end WangSorting.SiteWord
