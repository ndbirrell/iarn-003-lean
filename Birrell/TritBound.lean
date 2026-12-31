module

public import Birrell.TritBase
import Mathlib.Data.Fintype.Pigeonhole

/-! Paper 2. The two errors forced by merging a pair of letters. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Trit
open Birrell.Decode
noncomputable section

/-- Convert the mean of the twelve success probabilities to the signed score. -/
theorem score_eq (P : Table) : W P = 12 * success P - 6 := by
  norm_num [W_apply, col, success, Fin.sum_univ_four, Fin.sum_univ_three, signD]
  ring

/-- Any two different letters have Hamming distance two in their answer triples. -/
theorem two_disagreements {i l : Fin 4} (hil : i ≠ l) :
    (∑ j, if signD j i = signD j l then (0 : ℝ) else 1) = 2 := by
  fin_cases i <;> fin_cases l <;>
    first | exact (hil rfl).elim | norm_num [Fin.sum_univ_three, signD]

private def miss (P : Table) (i : Fin 4) (j : Fin 3) : ℝ :=
  if signD j i = 1 then 1 - P i j else P i j

private theorem total_miss (P : Table) :
    (∑ i, ∑ j, miss P i j) = 6 - W P := by
  norm_num [W_apply, col, miss, Fin.sum_univ_four, Fin.sum_univ_three, signD]
  ring

/-- Even randomized answers cannot undo a merger. Every disagreeing question
contributes one error on the pair, independently of how a tie is broken. -/
theorem merged_bound {P : Table} (hp : ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1)
    {i l : Fin 4} (hil : i ≠ l) (he : P i = P l) : W P ≤ 4 := by
  have nn (k : Fin 4) (j : Fin 3) : 0 ≤ miss P k j := by
    unfold miss
    split
    · exact sub_nonneg.mpr (hp k j).2
    · exact (hp k j).1
  have pair : 2 ≤ (∑ j, miss P i j) + ∑ j, miss P l j := by
    rw [← two_disagreements hil, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    split
    · exact add_nonneg (nn i j) (nn l j)
    · rename_i h
      rcases sign_value j i with hi | hi <;> rcases sign_value j l with hl | hl <;>
        norm_num [hi, hl] at h <;> norm_num [miss, hi, hl, he]
  have total := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k => ∑ j, miss P k j) (Finset.subset_univ {i, l})
    (fun k _ _ => Finset.sum_nonneg fun j _ => nn k j)
  rw [Finset.sum_pair hil, total_miss] at total
  linarith only [pair, total]

/-- A deterministic trit encoder has a collision by the pigeonhole principle. -/
theorem det_bound (a : Encoder) (b : Decoder) : W (play a b) ≤ 4 := by
  obtain ⟨i, l, hil, he⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by simp)
  refine merged_bound ?_ hil ?_
  · intro k j
    unfold play
    split <;> simp
  · funext j
    simp only [play, he]

/-- The same bound holds throughout the convex hull, allowing shared randomness. -/
theorem bound {P : Table} (h : P ∈ poly) : W P ≤ 4 := by
  have sub : vertices ⊆ {Q : Table | W Q ≤ 4} := by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact det_bound a b
  exact convexHull_min sub (convex_halfSpace_le W.isLinear 4) h

end
end Birrell.Trit
