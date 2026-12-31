module

public import Birrell.TritBound
public import Birrell.TritDirections
public import Birrell.TritRandom
public import Mathlib.Analysis.Convex.Exposed

/-! The classical trit comparison preceding Theorem 3 of Paper 2.
A facet is a proper nonempty face of affine codimension one.
Here the specified score functional exposes the face. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Trit
open Module
noncomputable section

theorem success_le {P : Table} (hp : P ∈ poly) : success P ≤ 5/6 := by
  linarith only [bound hp, score_eq P]

theorem optimal_iff {P : Table} (hp : P ∈ poly) : success P = 5/6 ↔ P ∈ face := by
  constructor
  · intro e
    exact ⟨hp, by linarith only [e, score_eq P]⟩
  · intro h
    linarith only [h.2, score_eq P]

/-- Every single-pair merger with the correct untied answers is optimal. -/
theorem merger_success (i l : Fin 4) (h : i ≠ l) (t : Fin 3 → Bool) :
    success (merge i l t) = 5/6 :=
  (optimal_iff (merge_mem i l h t).1).mpr (merge_mem i l h t)

theorem success_max : IsGreatest (success '' poly) (5/6) := by
  obtain ⟨A, ha⟩ := face_nonempty
  refine ⟨⟨A, ha.1, (optimal_iff ha.1).mpr ha⟩, ?_⟩
  rintro _ ⟨P, hp, rfl⟩
  exact success_le hp

theorem W_max : IsGreatest (W '' poly) 4 := by
  obtain ⟨A, ha⟩ := face_nonempty
  refine ⟨⟨A, ha.1, ha.2⟩, ?_⟩
  rintro _ ⟨P, hp, rfl⟩
  exact bound hp

theorem poly_convex : Convex ℝ poly := convex_convexHull ℝ _

theorem exposed_by_W : face = W.toContinuousLinearMap.toExposed poly := by
  ext P
  change P ∈ face ↔ P ∈ poly ∧ ∀ Q ∈ poly, W Q ≤ W P
  constructor
  · exact fun h => ⟨h.1, fun Q hq => (bound hq).trans_eq h.2.symm⟩
  · rintro ⟨hp, h⟩
    obtain ⟨A, ha⟩ := face_nonempty
    exact ⟨hp, le_antisymm (bound hp) (ha.2 ▸ h A ha.1)⟩

theorem face_exposed : IsExposed ℝ poly face := by
  rw [exposed_by_W]
  exact ContinuousLinearMap.toExposed.isExposed

theorem face_proper : face ⊂ poly := by
  refine ⟨face_exposed.subset, fun h => ?_⟩
  have hc := (h zero_two.mem).2
  norm_num at hc

/-- The face itself is the convex hull of the optimal deterministic plays. -/
theorem face_hull : face = convexHull ℝ (vertices ∩ face) := by
  apply Set.Subset.antisymm
  · let F := convexHull ℝ (vertices ∩ face)
    let S := {P ∈ poly | P ∈ face → P ∈ F}
    have sub : vertices ⊆ S := fun P hp =>
      ⟨subset_convexHull ℝ vertices hp, fun hf => subset_convexHull ℝ _ ⟨hp, hf⟩⟩
    have c : Convex ℝ S := by
      refine convex_iff_openSegment_subset.mpr ?_
      intro A ha B hb P hs
      refine ⟨poly_convex.openSegment_subset ha.1 hb.1 hs, fun hp => ?_⟩
      have e := face_exposed.isExtreme
      exact (convex_convexHull ℝ _).openSegment_subset
        (ha.2 (e.left_mem_of_mem_openSegment ha.1 hb.1 hp hs))
        (hb.2 (e.right_mem_of_mem_openSegment ha.1 hb.1 hp hs)) hs
    exact fun _ h => (convexHull_min sub c h.1).2 h
  · exact convexHull_min Set.inter_subset_right (face_exposed.convex poly_convex)

/-- Both dimensions are affine dimensions, computed on the spans of differences. -/
theorem facet :
    IsExposed ℝ poly face ∧ face.Nonempty ∧ face ⊂ poly ∧
    finrank ℝ (vectorSpan ℝ poly) = 12 ∧ finrank ℝ (vectorSpan ℝ face) = 11 :=
  ⟨face_exposed, face_nonempty, face_proper, full_dimension, face_dimension⟩

/-- The complete classical bound and its supporting hyperplane in probability coordinates. -/
theorem classical_trit :
    (∀ P : Table, W P = 12 * success P - 6) ∧
    IsGreatest (success '' poly) (5/6) ∧ IsGreatest (W '' poly) 4 ∧
    IsExposed ℝ poly face ∧ (∀ P : Table, P ∈ affineSpan ℝ face ↔ W P = 4) ∧
    finrank ℝ (vectorSpan ℝ poly) = 12 ∧ finrank ℝ (vectorSpan ℝ face) = 11 :=
  ⟨score_eq, success_max, W_max, face_exposed, face_affine, full_dimension, face_dimension⟩

end
end Birrell.Trit
