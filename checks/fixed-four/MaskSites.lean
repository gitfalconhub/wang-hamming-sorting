import TraceFour
import WordRoot
import SiteColumns

/-! Reindex the marked trace by the actual before-one heights.
All subsets of a given size are counted with their original multiplicities. -/
namespace WangSorting.MaskSites
open WangSorting WangSorting.WordRoot WangSorting.TraceFour WangSorting.TraceWords
set_option maxHeartbeats 1800000

def sel : List ℤ → ℕ → (List ℤ → ℤ) → ℤ
  | [], 0, f => f []
  | [], _+1, _ => 0
  | _ :: xs, 0, f => sel xs 0 f
  | x :: xs, k+1, f => sel xs (k+1) f + sel xs k (fun u => f (x :: u))

def marks (r : ℤ) : Mask → List ℤ
  | [] => []
  | none :: cs => r :: marks (r+1) cs
  | some x :: cs => marks (r + if x then 1 else -1) cs

theorem expansion (xs : List Bool) (j : ℕ) (r : ℤ) (f : List ℤ → ℤ) :
    ((masks xs j).map (fun cs => f (marks r cs))).sum =
    sel ((sites xs).map (· + r)) j f := by
  induction xs generalizing j r f with
  | nil => cases j <;> simp [masks,marks,sel,sites]
  | cons x xs ih =>
    have p : ∀ a : ℤ, a+1+r=a+(r+1) := by intro a; ring
    have n : ∀ a : ℤ, a+ -1+r=a+(r+ -1) := by intro a; ring
    cases x
    · simp [masks,marks,sites,List.map_map,Function.comp_def,n,ih]
    · cases j <;> simp [masks,marks,sites,sel,List.map_map,Function.comp_def,p,ih]
      exact ih _ (r+1) (fun u => f (r :: u))

def alt : List ℤ → ℤ
  | [] => 0
  | h :: hs => h - alt hs

theorem arc_total (cs : Mask) :
    arc false cs + arc true cs = WordRoot.score (erase cs) := by
  induction cs with
  | nil => simp [arc,erase,WordRoot.score]
  | cons a cs ih =>
    rcases a with _|(_|_) <;> simp only [erase,List.map_cons,score_cons,arc] <;>
      simp [erase] at ih ⊢ <;> omega

theorem arc_marks (cs : Mask) (r : ℤ) :
    alt (marks r cs) + arc false cs =
    if cs.count none % 2 = 0 then 0 else r + WordRoot.score (erase cs) := by
  induction cs generalizing r with
  | nil => simp [marks,alt,arc]
  | cons a cs ih =>
    cases a with
    | none =>
      have h := ih (r+1)
      have g := arc_total cs
      simp only [erase,List.map_cons,score_cons,marks,alt,arc,List.count_cons] at *
      simp at g h ⊢
      split_ifs at * <;> omega
    | some x =>
      have h := ih (r + if x then 1 else -1)
      simp only [erase,List.map_cons,score_cons,marks,arc,List.count_cons] at *
      simp at h ⊢
      split_ifs at * <;> omega

def value4 (m c : ℤ) (xs : List ℤ) := 16 - ShiftedSites.missing4 m (-alt xs-c)

theorem fourth_sites (xs : List Bool) (d : ℕ) :
    part 4 d xs 4 = sel (sites xs) 4
      (value4 ((xs.length : ℤ) - 2*d - 1) ((xs.count true : ℤ) - 1 - d)) := by
  rw [part_four]
  have h := expansion xs 4 0 (value4 ((xs.length : ℤ) - 2*d - 1) ((xs.count true : ℤ) - 1 - d))
  simp at h
  rw [← h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cs hc
  have z := arc_marks cs 0
  rw [(mask_spec xs 4 cs hc).1, if_pos (by decide)] at z
  unfold value4
  rw [show -alt (marks 0 cs) = arc false cs by omega]

end WangSorting.MaskSites
