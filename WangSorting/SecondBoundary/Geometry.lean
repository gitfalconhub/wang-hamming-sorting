import WangSorting.SecondBoundary.Alignment
import WangSorting.SecondBoundary.TripleCharge

namespace WangSorting.SecondBoundary.Geometry

open Finset WangEight.Original _root_.WangSorting.SecondBoundary.Alignment _root_.WangSorting.SecondBoundary.TripleCharge

def coreWord (B : ℕ → Bool) (N : ℕ) (i : Fin N) : Fin 2 := if B i.val then 1 else 0

/-- Exact finite family of open intervals between two distinct flanking sites
whose literal mismatch count attains the prescribed penultimate level. -/
def canonical (B : ℕ → Bool) (N d : ℕ) : Finset Ends :=
  ((range N) ×ˢ (range N)).filter fun (l,r) => l+2 ≤ r ∧ (errors B N (l,r)).card = d+1

private theorem mismatch_iff (B : ℕ → Bool) (N l r : ℕ) (i : Fin N) :
    window N (l+1) r i ≠ coreWord B N i ↔ B i.val ≠ decide (l < i.val ∧ i.val < r) := by
  have h : l+1 ≤ i.val ↔ l < i.val := by omega
  unfold window coreWord
  simp only [h]
  by_cases p : l < i.val ∧ i.val < r <;> cases b : B i.val <;> simp [p]

/-- The Nat-indexed error finset and the original Fin-indexed Hamming metric
count exactly the same set of positions. -/
theorem errors_eq_distance (B : ℕ → Bool) (N l r : ℕ) :
    (errors B N (l,r)).card = hammingDist (window N (l+1) r) (coreWord B N) := by
  let F := (univ : Finset (Fin N)).filter (fun i => window N (l+1) r i ≠ coreWord B N i)
  have eqn : F.map Fin.valEmbedding = errors B N (l,r) := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr i.isLt,(mismatch_iff B N l r i).mp (mem_filter.mp hi).2⟩
    · intro hj
      obtain ⟨hl,miss⟩ := mem_filter.mp hj
      let i : Fin N := ⟨j,mem_range.mp hl⟩
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mismatch_iff B N l r i).mpr miss⟩,rfl⟩
  change (errors B N (l,r)).card = F.card
  rw [←eqn, card_map]

private theorem to_one {B : ℕ → Bool} {N} {i : Fin N} (h : coreWord B N i=1) : B i.val=true := by
  cases b : B i.val <;> simp_all [coreWord]

private theorem to_zero {B : ℕ → Bool} {N} {i : Fin N} (h : coreWord B N i=0) : B i.val=false := by
  cases b : B i.val <;> simp_all [coreWord]

/-- Starting from the literal height and adjacent repeated bits, discharge all
three hypotheses of the interval and triple charge on the canonical family. -/
theorem literal_geometry (B : ℕ → Bool) (N d i : ℕ) (inside : i+1<N)
    (repeatBit : B i = B (i+1)) (many : 3 ≤ jumps (coreWord B N))
    (height : ∀ z : Fin N → Fin 2, jumps z ≤ 4 → hammingDist z (coreWord B N) ≤ d+2) :
    (∀ e ∈ canonical B N d, Aligned B N e) ∧
    (∀ e ∈ canonical B N d, (errors B N e).card=d+1) ∧
    (∀ e ∈ canonical B N d, i+1 ∈ errors B N e) := by
  have each (l r : ℕ) (mem : (l,r) ∈ canonical B N d) :
      Aligned B N (l,r) ∧ (errors B N (l,r)).card = d+1 ∧ i+1 ∈ errors B N (l,r) := by
    obtain ⟨bounds,width,dist⟩ := mem_filter.mp mem
    change l+2 ≤ r at width
    change (errors B N (l,r)).card=d+1 at dist
    have hr := mem_range.mp (mem_product.mp bounds).2
    have hdist := (errors_eq_distance B N l r).symm.trans dist
    have near : ∀ z : Fin N → Fin 2, jumps z ≤ 4 → hammingDist z (coreWord B N) ≤
        hammingDist (window N (l+1) r) (coreWord B N)+1 := by
      intro z hz; rw [hdist]; exact height z hz
    have hfl := aligned_flanks (a:=l+1) (b:=r) (coreWord B N) (by omega) (by omega) hr many near
    have flank : Aligned B N (l,r) := by
      refine ⟨width,hr,?_,to_zero hfl.2.1,to_zero hfl.2.2.1,to_one hfl.2.2.2⟩
      exact to_one hfl.1
    let u : Fin N := ⟨i,by omega⟩
    let v : Fin N := ⟨i+1,inside⟩
    have equal : coreWord B N u = coreWord B N v := by simp [coreWord,u,v,repeatBit]
    have non := equal_neighbors_disagree (a:=l+1) (b:=r) (coreWord B N)
      (by omega) (by omega) hr many near u v rfl equal
    exact ⟨flank,dist,mem_filter.mpr ⟨mem_range.mpr inside,(mismatch_iff B N l r v).mp non.2⟩⟩
  exact ⟨fun ⟨l,r⟩ h => (each l r h).1,fun ⟨l,r⟩ h => (each l r h).2.1,
    fun ⟨l,r⟩ h => (each l r h).2.2⟩

end WangSorting.SecondBoundary.Geometry
