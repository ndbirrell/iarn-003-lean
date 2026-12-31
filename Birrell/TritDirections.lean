module

public import Birrell.TritTies

/-! Change the merged pair to obtain the two remaining directions.
This identifies the affine hull of the entire equality face. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Trit
open Module
noncomputable section

/-- Three mergers, one for each permutation of the column scores. -/
theorem three_scores :
    ∃ A ∈ face, ∃ B ∈ face, ∃ C ∈ face,
      scores A = ![2,1,1] ∧ scores B = ![1,2,1] ∧ scores C = ![1,1,2] := by
  let t : Fin 3 → Bool := fun _ => false
  refine ⟨_, merge_mem 0 1 (by decide) t, _, merge_mem 0 2 (by decide) t,
    _, merge_mem 0 3 (by decide) t, ?_, ?_, ?_⟩
  · funext j
    rw [scores_apply, merge_col 0 1 (by decide)]
    fin_cases j <;> norm_num [Decode.signD]
  · funext j
    rw [scores_apply, merge_col 0 2 (by decide)]
    fin_cases j <;> norm_num [Decode.signD]
  · funext j
    rw [scores_apply, merge_col 0 3 (by decide)]
    fin_cases j <;> norm_num [Decode.signD]

theorem face_nonempty : face.Nonempty :=
  ⟨_, merge_mem 0 1 (by decide) (fun _ => false)⟩

theorem face_le_ker : vectorSpan ℝ face ≤ LinearMap.ker W := by
  obtain ⟨A, ha⟩ := face_nonempty
  rw [vectorSpan_eq_span_vsub_set_right ℝ ha]
  apply Submodule.span_le.mpr
  rintro _ ⟨B, hb, rfl⟩
  change W (B - A) = 0
  rw [map_sub, hb.2, ha.2, sub_self]

/-- Any zero-sum change of scores is a combination of the two differences
with the third merger. -/
theorem score_image : (vectorSpan ℝ face).map scores = LinearMap.ker total := by
  apply le_antisymm
  · rintro _ ⟨P, hp, rfl⟩
    rw [LinearMap.mem_ker, total_scores]
    exact LinearMap.mem_ker.mp (face_le_ker hp)
  · intro x hx
    obtain ⟨A, ha, B, hb, C, hc, ea, eb, ec⟩ := three_scores
    have hsum : x 0 + x 1 + x 2 = 0 := by
      simpa [total, Fin.sum_univ_three] using LinearMap.mem_ker.mp hx
    refine ⟨x 0 • (A - C) + x 1 • (B - C), ?_, ?_⟩
    · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ ha hc))
        (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hb hc))
    · rw [map_add, map_smul, map_smul, map_sub, map_sub, ea, eb, ec]
      funext j
      fin_cases j <;> norm_num
      linarith only [hsum]

theorem score_image_dimension : finrank ℝ ((vectorSpan ℝ face).map scores) = 2 := by
  rw [score_image, total_nullity]

/-- Match the three scores first. The residual is a sum of tie directions. -/
theorem face_span : vectorSpan ℝ face = LinearMap.ker W := by
  refine le_antisymm face_le_ker ?_
  intro P hp
  have h : scores P ∈ (vectorSpan ℝ face).map scores := by
    rw [score_image, LinearMap.mem_ker, total_scores]
    exact LinearMap.mem_ker.mp hp
  obtain ⟨Q, hq, eq⟩ := Submodule.mem_map.mp h
  have sub : P - Q ∈ LinearMap.ker scores := by
    rw [LinearMap.mem_ker, map_sub, eq, sub_self]
  simpa using (vectorSpan ℝ face).add_mem (scores_ker_le sub) hq

theorem face_affine (P : Table) : P ∈ affineSpan ℝ face ↔ W P = 4 := by
  obtain ⟨A, ha⟩ := face_nonempty
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (mem_affineSpan ℝ ha),
    direction_affineSpan, face_span, LinearMap.mem_ker, vsub_eq_sub, map_sub, ha.2,
    sub_eq_zero]

theorem face_dimension : finrank ℝ (vectorSpan ℝ face) = 11 := by
  rw [face_span]
  have h : W ≠ 0 := by
    intro e
    obtain ⟨A, ha⟩ := face_nonempty
    have hA := ha.2
    rw [e] at hA
    norm_num at hA
  have d := Dual.finrank_ker_add_one_of_ne_zero h
  rw [table_dimension] at d
  exact Nat.add_right_cancel (show finrank ℝ (LinearMap.ker W) + 1 = 11 + 1 from d)

end
end Birrell.Trit
