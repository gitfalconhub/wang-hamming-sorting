import MaskSites
/-! Linear sums over marked sites. The incidence identity counts each unordered
pair once for every possible further site, including repeated heights. -/
namespace WangSorting.Selections
open WangSorting.MaskSites Finset
set_option maxHeartbeats 1800000

theorem zero_sel (z : List ℤ) (f : List ℤ → ℤ) : sel z 0 f = f [] := by
  induction z <;> simp_all [sel]

theorem congr_sel (z : List ℤ) (j : ℕ) (f g : List ℤ → ℤ)
    (h : ∀ v : List ℤ, v.length = j → f v = g v) : sel z j f = sel z j g := by
  induction z generalizing j f g with
  | nil => cases j <;> simp [sel,h []]
  | cons a z ih =>
    cases j with
    | zero => exact ih 0 f g h
    | succ j =>
      rw [sel,sel, ih (j+1) f g h]
      exact congrArg (_ + ·) (ih j _ _ fun v hv => h (a::v) (by simp [hv]))

theorem map_sel (z : List ℤ) (j : ℕ) (g : ℤ → ℤ) (f : List ℤ → ℤ) :
    sel (z.map g) j f = sel z j (fun v => f (v.map g)) := by
  induction z generalizing j f with
  | nil => cases j <;> simp [sel]
  | cons a z ih => cases j <;> simp [sel,ih]

theorem add_sel (z : List ℤ) (j : ℕ) (f g : List ℤ → ℤ) :
    sel z j (fun v => f v + g v) = sel z j f + sel z j g := by
  induction z generalizing j f g with
  | nil => cases j <;> simp [sel]
  | cons a z ih =>
    cases j with
    | zero => exact ih _ f g
    | succ j =>
      simp only [sel, ih (j+1) f g, ih j (fun v => f (a::v)) (fun v => g (a::v))]
      abel

theorem sub_sel (z : List ℤ) (j : ℕ) (f g : List ℤ → ℤ) :
    sel z j (fun v => f v - g v) = sel z j f - sel z j g := by
  induction z generalizing j f g with
  | nil => cases j <;> simp [sel]
  | cons a z ih =>
    cases j with
    | zero => exact ih _ f g
    | succ j =>
      simp only [sel, ih (j+1) f g, ih j (fun v => f (a::v)) (fun v => g (a::v))]
      abel

theorem mul_sel (z : List ℤ) (j : ℕ) (r : ℤ) (f : List ℤ → ℤ) :
    sel z j (fun v => r * f v) = r * sel z j f := by
  induction z generalizing j f with
  | nil => cases j <;> simp [sel]
  | cons a z ih =>
    cases j with
    | zero => exact ih _ f
    | succ j => simp only [sel, ih (j+1) f, ih j (fun v => f (a::v)),mul_add]

theorem const_sel (z z' : List ℤ) (h : z.length = z'.length) (j : ℕ) (r : ℤ) :
    sel z j (fun _ => r) = sel z' j (fun _ => r) := by
  induction z generalizing z' j with
  | nil => cases z' <;> simp_all
  | cons a z ih =>
    cases z' with
    | nil => simp at h
    | cons b z' =>
      simp at h
      cases j <;> simp [sel,ih z' h]

def one (f : ℤ → ℤ) : List ℤ → ℤ | [x] => f x | _ => 0
def both (f : ℤ → ℤ → ℤ) : List ℤ → ℤ | [x,y] => f x y | _ => 0
def edges (f : ℤ → ℤ → ℤ) : List ℤ → ℤ
  | [x,y,z] => f x y + f y z + f x z
  | _ => 0

theorem one_const (z : List ℤ) (t : ℤ) :
    sel z 1 (fun _ => t) = z.length*t := by
  induction z with
  | nil => simp [sel]
  | cons a z ih => rw [sel,zero_sel,ih]; simp; ring

theorem vertex (z : List ℤ) (f : ℤ → ℤ) :
    sel z 2 (both fun x y => f x + f y) = ((z.length:ℤ)-1) * sel z 1 (one f) := by
  induction z with
  | nil => simp [sel]
  | cons a z ih =>
    have h : sel z 1 (fun u => both (fun x y => f x + f y) (a::u)) =
        sel z 1 (fun _ => f a) + sel z 1 (one f) := by
      rw [← add_sel]
      apply congr_sel
      intro u hu
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hu
      rfl
    rw [sel,sel,h,zero_sel,ih,one_const]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,one]
    ring

theorem two_list {u : List ℤ} (h : u.length = 2) : ∃ b c, u = [b,c] := by
  cases u with
  | nil => simp at h
  | cons b u =>
    simp at h
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp h
    exact ⟨b,c,rfl⟩

theorem three_list {u : List ℤ} (h : u.length = 3) : ∃ a b c, u = [a,b,c] := by
  cases u with
  | nil => simp at h
  | cons a u =>
    simp at h
    obtain ⟨b,c,rfl⟩ := two_list h
    exact ⟨a,b,c,rfl⟩

theorem incidence (z : List ℤ) (f : ℤ → ℤ → ℤ) :
    sel z 3 (edges f) = ((z.length:ℤ)-2) * sel z 2 (both f) := by
  induction z with
  | nil => simp [sel]
  | cons a z ih =>
    have h : sel z 2 (fun u => edges f (a::u)) =
        sel z 2 (both f) + sel z 2 (both fun x y => f a x + f a y) := by
      rw [← add_sel]
      apply congr_sel
      intro u hu
      obtain ⟨b,c,rfl⟩ := two_list hu
      simp only [edges,both]
      abel
    have e : sel z 1 (fun u => both f (a::u)) = sel z 1 (one (f a)) := by
      apply congr_sel
      intro u hu
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hu
      rfl
    rw [sel,sel,h,e,ih,vertex]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem last_sel (z : List ℤ) (a : ℤ) (j : ℕ) (f : List ℤ → ℤ) :
    sel (z++[a]) (j+1) f = sel z (j+1) f + sel z j (fun u => f (u++[a])) := by
  induction z generalizing f j with
  | nil => cases j <;> simp [sel]
  | cons b z ih =>
    cases j with
    | zero =>
      simp only [List.cons_append,sel,ih,zero_sel]
      abel
    | succ j =>
      rw [List.cons_append]
      simp only [sel,ih,List.cons_append]
      abel

def seg (H : ℕ → ℤ) : ℕ → List ℤ
  | 0 => []
  | n+1 => seg H n ++ [H (n+1)]

theorem sum_last (H : ℕ → ℤ) (n j : ℕ) (f : List ℤ → ℤ) :
    sel (seg H n) (j+1) f = ∑ b ∈ Ico 1 (n+1),
      sel (seg H (b-1)) j (fun u => f (u++[H b])) := by
  induction n with
  | zero => simp [seg,sel]
  | succ n ih =>
    rw [seg,last_sel,ih,sum_Ico_succ_top (by omega : 1 ≤ n+1),Nat.add_sub_cancel]

theorem one_sum (H : ℕ → ℤ) (b : ℕ) (hb : 1 ≤ b) (f : List ℤ → ℤ) :
    sel (seg H (b-1)) 1 f = ∑ i ∈ Ico 1 b, f [H i] := by
  rw [sum_last H (b-1) 0 f,Nat.sub_add_cancel hb]
  simp [zero_sel]

theorem two_sum (H : ℕ → ℤ) (b : ℕ) (hb : 1 ≤ b) (f : List ℤ → ℤ) :
    sel (seg H (b-1)) 2 f = ∑ j ∈ Ico 1 b, ∑ i ∈ Ico 1 j, f [H i,H j] := by
  rw [sum_last H (b-1) 1 f,Nat.sub_add_cancel hb]
  apply sum_congr rfl
  intro j hj
  rw [one_sum H j (mem_Ico.mp hj).1]
  rfl

end WangSorting.Selections
