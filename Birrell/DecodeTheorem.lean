module

public import Birrell.DecodeMixed
public import Birrell.DecodeIntegral
public import Birrell.DecodeAttain

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open MeasureTheory Filter
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → ℕ}


theorem theorem1 {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (ρ : ∀ w, Fin 4 → M (d w) (d w)) (P : ∀ w, M (d w) (d w)) (O : ∀ w, Fin 3 → M (d w) (d w))
    (h : ∀ᵐ w ∂μ, (∀ i, Density (ρ w i)) ∧ IsStarProjection (P w) ∧
      (P w).rank = 2 ∧ ∀ j, BinaryObservable (O w j))
    (iv : ∀ j, Integrable (fun w => response (withPrior (ρ w)) (O w) j) μ)
    (ic : Integrable (fun w => paperCost (P w) (ρ w)) μ)
    (budget : (∫ w, paperCost (P w) (ρ w) ∂μ) ≤ e ∨
      ∀ᵐ w ∂μ, ∀ i, 1-(P w*ρ w i).trace.re ≤ e) :
    let b := avg μ (fun w => response (withPrior (ρ w)) (O w))
    (∑ j, (b j)^2) ≤ S e ∧ (∑ j,b j)/3 ≤ C e ∧
    (e < 1/2 → (∑ j,b j)/3 = C e → ∀ᵐ w ∂μ,
      ∃ A, WeightedFour A ∧ (∀ i, withPrior (ρ w) i = pureLetters A i) ∧ Shape e (P w) A) := by
  have cost : (∫ w, paperCost (P w) (ρ w) ∂μ) ≤ e := by
    rcases budget with bd | bd
    · exact bd
    have ub : ∀ᵐ w ∂μ, paperCost (P w) (ρ w) ≤ e := by
      filter_upwards [bd] with w hw
      rw [paperCost,Matrix.mul_sum,trace_sum,Complex.re_sum]
      simp [Fin.sum_univ_succ]
      linarith [hw 0,hw 1,hw 2,hw 3]
    simpa using integral_mono_ae ic (integrable_const e) ub
  obtain ⟨b1,b2,eq⟩ := average_bound (v:=fun w => response (withPrior (ρ w)) (O w))
    lo hi iv ic cost (fun u => by
      filter_upwards [h] with w hw
      rw [paper_cost_eq]
      exact (mixed_margin lo hi hw.2.1 hw.2.2.1.le hw.2.2.2 hw.1 u).1)
  refine ⟨b1,b2,fun lt he => ?_⟩
  filter_upwards [h,eq he] with w hw hz
  rw [paper_cost_eq] at hz
  exact (mixed_margin lo hi hw.2.1 hw.2.2.1.le hw.2.2.2 hw.1 _).2 lt rfl hz

end
end Birrell.Decode
