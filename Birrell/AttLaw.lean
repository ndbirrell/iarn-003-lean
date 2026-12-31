module

public import Birrell.MonitorHull

/-! Realise a convex hull point as the mean of a probability law on the records. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Att
open MeasureTheory
open scoped ENNReal

/-- A finite mixture gives a law on the record space itself, with no measurable
selection of a physical witness required. -/
theorem hull_law {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : Set E} {x : E}
    (h : x ∈ convexHull ℝ s) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧ Integrable (fun z => z) μ ∧
      (∀ᵐ z ∂μ, z ∈ s) ∧ x = ∫ z, z ∂μ := by
  rw [Monitor.finite_hull] at h
  simp only [Set.mem_iUnion,exists_prop] at h
  obtain ⟨n,_,⟨w,z⟩,⟨⟨hw,hs⟩,hz⟩,rfl⟩ := h
  let ν (i : Fin n) := ENNReal.ofReal (w i) • Measure.dirac (z i)
  have hi : Integrable (fun y => y) (Measure.sum ν) := by
    refine integrable_sum_measure (fun i => ?_) (hasSum_fintype _).summable
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨Measure.sum ν,⟨?_⟩,hi,?_,?_⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [ν,smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),hs,ENNReal.ofReal_one]
  · refine Measure.ae_sum_iff.mpr fun i => ?_
    unfold ν
    apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    exact hz i
  · rw [integral_sum_measure hi,tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ν,integral_smul_measure,ENNReal.toReal_ofReal (hw i)]

end Birrell.Decode.Att
