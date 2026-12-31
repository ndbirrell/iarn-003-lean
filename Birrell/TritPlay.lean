module

public import Birrell.TritBase

/-! A single merger and the directions obtained by changing just one tie. -/

@[expose] public section
set_option autoImplicit false
namespace Birrell.Trit
noncomputable section

/-- Give the correct answer except when the two merged inputs disagree. -/
def answer (i l : Fin 4) (t : Fin 3 → Bool) (k : Fin 4) (j : Fin 3) : Bool :=
  if (k = i ∨ k = l) ∧ Decode.signD j i ≠ Decode.signD j l then t j
  else if Decode.signD j k = 1 then true else false

def merge (i l : Fin 4) (t : Fin 3 → Bool) : Table :=
  fun k j => if answer i l t k j then 1 else 0

/-- Identify input `l` with `i`, then index the three remaining inputs by a trit. -/
theorem merge_play (i l : Fin 4) (h : i ≠ l) (t : Fin 3 → Bool) :
    ∃ (a : Encoder) (b : Decoder), merge i l t = play a b := by
  let rep (k : Fin 4) := if k = l then i else k
  have ok (k : Fin 4) : rep k ≠ l := by
    unfold rep
    split <;> assumption
  choose a ha using fun k => Fin.exists_succAbove_eq (ok k)
  refine ⟨a, fun m => answer i l t (l.succAbove m), ?_⟩
  funext k j
  simp only [play, merge, ha]
  by_cases hk : k = l
  · subst k
    by_cases he : Decode.signD j i = Decode.signD j l <;> simp [rep, answer, he]
  · simp [rep, hk]

set_option maxHeartbeats 800000 in
/-- A shared sign gives column score two. Opposite signs cost exactly one
point for either choice of the common answer. -/
theorem merge_col (i l : Fin 4) (h : i ≠ l) (t : Fin 3 → Bool) (j : Fin 3) :
    col j (merge i l t) = if Decode.signD j i = Decode.signD j l then 2 else 1 := by
  rw [col, Fin.sum_univ_four]
  fin_cases i <;> fin_cases l <;> try exact (h rfl).elim
  all_goals
    fin_cases j <;> norm_num [merge, answer, Decode.signD] <;> split <;> norm_num

theorem merge_mem (i l : Fin 4) (h : i ≠ l) (t : Fin 3 → Bool) : merge i l t ∈ face := by
  refine ⟨?_, ?_⟩
  · obtain ⟨a, b, eq⟩ := merge_play i l h t
    rw [eq]
    exact play_mem a b
  · rw [W_apply]
    simp_rw [merge_col i l h]
    fin_cases i <;> fin_cases l <;> try exact (h rfl).elim
    all_goals norm_num [Decode.signD, Fin.sum_univ_succ]

/-- Flipping a tie moves both entries in its pair and changes no other entry. -/
theorem edge_mem (i l : Fin 4) (j : Fin 3) (h : Decode.signD j i ≠ Decode.signD j l) :
    edge i l j ∈ vectorSpan ℝ face := by
  have hil : i ≠ l := fun e => h (congrArg (Decode.signD j) e)
  let t (m : Fin 3) := decide (m = j)
  have diff : edge i l j = merge i l t -ᵥ merge i l (fun _ => false) := by
    funext k m
    by_cases hm : m = j
    · subst m
      by_cases hi : k = i <;> by_cases hl : k = l <;>
        simp_all [edge, unitEntry, vsub_eq_sub, merge, answer, t]
    · simp [edge, unitEntry, vsub_eq_sub, merge, answer, t, hm]
  rw [diff]
  exact vsub_mem_vectorSpan ℝ (merge_mem i l hil t) (merge_mem i l hil _)

end
end Birrell.Trit
