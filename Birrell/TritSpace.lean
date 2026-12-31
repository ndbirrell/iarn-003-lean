module

public import Birrell.TritBase

/-! The ambient space and the three column scores for the classical trit game. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Trit
open Module
noncomputable section

/-- Only messages zero and one are used. -/
def TwoMessages (P : Table) : Prop :=
  ∃ (a : Fin 4 → Fin 2) (b : Decoder), play (fun i => (a i).castSucc) b = P

theorem TwoMessages.mem {P : Table} (h : TwoMessages P) : P ∈ poly := by
  obtain ⟨a, b, rfl⟩ := h
  exact play_mem _ _

theorem zero_two : TwoMessages 0 := by
  refine ⟨fun _ => 0, fun _ _ => false, ?_⟩
  funext i j
  simp [play]

/-- Send the bit indicating whether the input was i. Answer + precisely
when the bit is one and the question is j. -/
theorem unit_two (i : Fin 4) (j : Fin 3) : TwoMessages (unitEntry i j) := by
  refine ⟨fun k => if k = i then 1 else 0, fun m n => decide (m = 1 ∧ n = j), ?_⟩
  funext k n
  by_cases h : k = i <;> simp [play, unitEntry, h]

theorem table_sum (P : Table) : ∑ i, ∑ j, P i j • unitEntry i j = P := by
  funext k m
  simp [Finset.sum_apply, unitEntry, ite_and, mul_ite]

theorem poly_span : vectorSpan ℝ poly = ⊤ := by
  apply top_unique
  intro P _
  rw [← table_sum P]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (unit_two i j).mem zero_two.mem

theorem full_dimension : finrank ℝ (vectorSpan ℝ poly) = 12 := by
  rw [poly_span, finrank_top]
  exact table_dimension

/-- Linear projection to the three column scores. -/
def scores : Table →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun P j := col j P
  map_add' P Q := by funext j; exact col_add j P Q
  map_smul' r P := by funext j; exact col_smul j r P

theorem scores_apply (P : Table) (j : Fin 3) : scores P j = col j P := rfl

/-- The first input has all three signs positive. -/
theorem sign_zero (j : Fin 3) : Decode.signD j 0 = 1 := by
  fin_cases j <;> rfl

theorem scores_onto : Function.Surjective scores := by
  intro x
  refine ⟨fun i j => if i = 0 then x j else 0, ?_⟩
  funext j
  simp [scores_apply, col, mul_ite, sign_zero]

/-- The directions that preserve all three column scores have dimension nine. -/
theorem scores_nullity : finrank ℝ (LinearMap.ker scores) = 9 := by
  have r := scores.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr scores_onto, finrank_top, finrank_pi, Fintype.card_fin] at r
  rw [table_dimension] at r
  omega

def total : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, x j
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum]

theorem total_scores (P : Table) : total (scores P) = W P := rfl

theorem total_nullity : finrank ℝ (LinearMap.ker total) = 2 := by
  have h : total ≠ 0 := by
    intro e
    have : total (fun _ => 1) = 0 := by rw [e]; rfl
    norm_num [total] at this
  have d := Dual.finrank_ker_add_one_of_ne_zero h
  rw [finrank_pi, Fintype.card_fin] at d
  omega

end
end Birrell.Trit
