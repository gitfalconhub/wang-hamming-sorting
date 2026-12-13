import WangEight.Words

/-! The definitions of jumps and volume below are from the Left to Solve
statement for mo-491521, credited to @sarrazola, at open-math-agents commit
ffb72abdd731d6916cafe00b496f141cddb50081. Only the two definitions are
reproduced. The open conjecture is not imported. -/
namespace WangEight.Original

def jumps {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1 ∧ x i ≠ x j)).card

def volume (n k d : ℕ) (y : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → Fin 2 => jumps x ≤ k ∧ hammingDist x y ≤ d)).card

theorem jumps_eq {n : ℕ} (x : Fin n → Fin 2) : Words.jumps x = jumps x := by
  cases n with
  | zero => simp [Words.jumps,jumps]
  | succ m =>
    unfold Words.jumps jumps
    apply Finset.card_bij (fun (i : Fin m) _ => i.castSucc)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.succ,rfl,(Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ eq
      exact Fin.ext (congrArg (Fin.val : Fin (m+1) → ℕ) eq)
    · intro b hb
      obtain ⟨j,hj,hne⟩ := (Finset.mem_filter.mp hb).2
      let i : Fin m := ⟨b.val, by have := j.isLt; omega⟩
      have hcast : i.castSucc = b := Fin.ext rfl
      have hsucc : i.succ = j := Fin.ext hj.symm
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [hcast,hsucc] using hne⟩,hcast⟩

theorem volume_eq {n k d : ℕ} (y : Fin n → Fin 2) : Words.volume n k d y = volume n k d y := by
  simp only [Words.volume,volume,jumps_eq]

end WangEight.Original
