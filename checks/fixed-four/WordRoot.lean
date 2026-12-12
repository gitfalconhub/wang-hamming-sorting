import WangSorting.CoreCertificatePacking

/-! Rooting a word at the first minimum among its before-one heights.
Earlier one-sites wrap and therefore need the strict height advantage.
The final bit is forced by the resulting bound and the nonpositive drift. -/
namespace WangSorting.WordRoot

set_option maxHeartbeats 1200000

def sites : List Bool → List ℤ
  | [] => []
  | x :: xs => (if x then [0] else []) ++
      (sites xs).map (fun z => z + (if x then 1 else -1))

def score (xs : List Bool) : ℤ := (xs.count true : ℤ) - (xs.count false : ℤ)

theorem score_cons (x : Bool) (xs : List Bool) :
    score (x::xs) = score xs + (if x then 1 else -1) := by
  cases x <;> simp [score] <;> omega

theorem score_append (xs ys : List Bool) :
    score (xs ++ ys) = score xs + score ys := by
  simp only [score,List.count_append,Nat.cast_add]
  omega

theorem sites_length (xs : List Bool) : (sites xs).length = xs.count true := by
  induction xs with
  | nil => simp [sites]
  | cons x xs ih =>
    cases x <;> simp [sites,ih]

theorem sites_append (xs ys : List Bool) :
    sites (xs ++ ys) = sites xs ++ (sites ys).map (fun z => z + score xs) := by
  induction xs with
  | nil => simp [sites,score]
  | cons x xs ih =>
    simp only [List.cons_append, sites, ih, score_cons, List.map_append,
      List.map_map, Function.comp_def, List.append_assoc, add_assoc]

theorem terminal_one (xs : List Bool) :
    score xs ∈ sites (xs ++ [true]) := by
  rw [sites_append]
  simp [sites]

/-- At the first minimum among the heights immediately before a one,
the earlier sites are strictly higher and all subsequent sites are at
nonnegative relative heights. -/
theorem first_low (xs : List Bool) (hw : true ∈ xs) :
    ∃ a t : List Bool, xs = a ++ (true :: t) ∧
      (∀ z ∈ sites a, score a < z) ∧ (∀ z ∈ sites (true :: t), 0 ≤ z) := by
  induction xs with
  | nil => simp at hw
  | cons x xs ih =>
    by_cases u : true ∈ xs
    · obtain ⟨a,t,eq,early,late⟩ := ih u
      subst xs
      cases x with
      | false =>
        refine ⟨false::a,t,rfl,?_,late⟩
        intro z h
        simp only [sites, Bool.false_eq_true, if_false, List.nil_append, List.mem_map] at h
        obtain ⟨v,hv,rfl⟩ := h
        rw [score_cons]
        exact add_lt_add_left (early v hv) _
      | true =>
        by_cases neg : score a + 1 < 0
        · refine ⟨true::a,t,rfl,?_,late⟩
          intro z h
          simp only [sites,if_true,List.singleton_append,List.mem_cons,List.mem_map] at h
          rw [score_cons,if_pos rfl]
          rcases h with rfl|⟨v,hv,rfl⟩
          · exact neg
          have p := early v hv
          omega
        refine ⟨[],a ++ (true::t),rfl,by simp [sites],?_⟩
        intro z h
        rw [sites] at h
        simp only [if_true,List.singleton_append,List.mem_cons,List.mem_map] at h
        rcases h with rfl|⟨v,hv,rfl⟩
        · exact le_rfl
        rw [sites_append] at hv
        rcases List.mem_append.mp hv with h|h
        · have p := early v h
          omega
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        have p := late y hy
        omega
    have empty : sites xs = [] := List.length_eq_zero_iff.mp
      ((sites_length xs).trans (List.count_eq_zero_of_not_mem u))
    have xtrue : x = true := ((List.mem_cons.mp hw).resolve_right u).symm
    subst x
    exact ⟨[],xs,rfl,by simp [sites],by simp [sites,empty]⟩

/-- In a nonpositive-drift word a terminal one would have height −Q−1,
which is excluded even at the balanced endpoint Q=0. -/
theorem last_false (ys : List Bool) (Q : ℤ) (hq : 0 ≤ Q)
    (total : score (true :: ys) = -Q)
    (floor : ∀ z ∈ sites (true :: ys), min 0 (1-Q) ≤ z) :
    ∃ u : List Bool, ys = u ++ [false] := by
  rcases List.eq_nil_or_concat ys with rfl|⟨u,x,e⟩
  · have one : score [true] = 1 := by simp [score]
    omega
  rw [List.concat_eq_append] at e
  subst ys
  cases x with
  | false => exact ⟨u,rfl⟩
  | true =>
    have bound := floor _ (terminal_one (true::u))
    change score ((true::u) ++ [true]) = -Q at total
    rw [score_append, show score [true] = 1 by simp [score]] at total
    omega

/-- A root at the first minimum before a one works uniformly for all
nonnegative zero surpluses, including the balanced case. -/
theorem root (xs : List Bool) (hw : 1 ≤ xs.count true) (hQ : xs.count true ≤ xs.count false)
    (Q : ℤ) (eq : Q = (xs.count false : ℤ) - xs.count true) :
    ∃ a b u : List Bool, xs = a ++ b ∧ b ++ a = true :: (u ++ [false]) ∧
      ∀ z ∈ sites (true :: (u ++ [false])), min 0 (1-Q) ≤ z := by
  obtain ⟨a,t,split,early,late⟩ := first_low xs (List.count_pos_iff.mp hw)
  have hq : 0 ≤ Q := by omega
  have total : score xs = -Q := by unfold score; omega
  rw [split,score_append] at total
  have floor : ∀ z ∈ sites ((true :: t) ++ a), min 0 (1-Q) ≤ z := by
    intro z hz
    rw [sites_append] at hz
    rcases List.mem_append.mp hz with h|h
    · exact (min_le_left _ _).trans (late z h)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have strict := early v hv
    exact (min_le_right _ _).trans (by omega)
  have drift : score ((true :: t) ++ a) = -Q := by rw [score_append]; omega
  obtain ⟨u,endEq⟩ := last_false (t ++ a) Q hq drift floor
  have rot : (true :: t) ++ a = true :: (u ++ [false]) := by
    rw [List.cons_append,endEq]
  rw [rot] at floor
  exact ⟨a,true::t,u,split,rot,floor⟩

end WangSorting.WordRoot
