module

public import Birrell.FiveProtocol
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
set_option autoImplicit false
namespace Birrell.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d D k : ℕ} {γ a b : ℝ} {π : Fin D → ℝ} {m v T : Ω → ℝ}

/-- The convex hull in the rank problem includes arbitrary shared-seed
laws of cost and score for the original three-outcome protocol. -/
theorem rank_average (im : Integrable m μ) (iT : Integrable T μ)
    (h : ∀ᵐ w ∂μ, (m w,T w) ∈ rawRank d γ k) :
    (∫ w, m w ∂μ, ∫ w, T w ∂μ) ∈ rankPairs (game d γ) k := by
  have hc : IsCompact (rankPairs (game d γ) k) := compact_hull (compact_singleRank _ _)
  have hs : rawRank d γ k ⊆ rankPairs (game d γ) k := by
    rw [← raw_rank_eq]
    exact subset_convexHull ℝ _
  rw [← integral_pair im iT]
  exact (convex_convexHull ℝ _).integral_mem hc.isClosed
    (h.mono fun _ hw => hs hw) (im.prodMk iT)

/-- Only integrability of the three scalar rates is needed. The internal
measurement and the output probabilities may depend on the seed. -/
theorem trial_average (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (h : ∀ᵐ w ∂μ, (m w,v w,T w) ∈ rawTrial d γ π) :
    (∫ w, m w ∂μ, ∫ w, v w ∂μ, ∫ w, T w ∂μ) ∈ observed (game d γ) π := by
  have hc : IsCompact (observed (game d γ) π) := compact_hull (compact_singleTrial _ _)
  have hs : rawTrial d γ π ⊆ observed (game d γ) π := by
    rw [← raw_observed_eq]
    exact subset_convexHull ℝ _
  rw [← integral_pair iv iT,← integral_pair im (iv.prodMk iT)]
  exact (convex_convexHull ℝ _).integral_mem hc.isClosed
    (h.mono fun _ hw => hs hw) (im.prodMk (iv.prodMk iT))

/-- Paper 2, Theorem 5 in terms of the three observable averages.
The optimality statements at fixed intercept are in theorem5. -/
theorem theorem5_average (dim : d = D+2) (hg : 0 < γ) (hb : 0 ≤ b)
    (line : ∀ x ∈ Set.Icc (0:ℝ) 1, Phi (game d γ) 2 x ≤ a+b*x)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (h : ∀ᵐ w ∂μ, (m w,v w,T w) ∈ rawTrial d γ (uniform D)) :
    (4 ≤ d → a < 1 → 19/20 ≤ b →
      (∫ w, T w ∂μ) ≤ a + b*(∫ w, m w ∂μ) + (1-a)*D/2*(∫ w, v w ∂μ)) ∧
    (d = 3 → a ≤ 7/8 →
      (∫ w, T w ∂μ) ≤ a + b*(∫ w, m w ∂μ) + (7/8-a)*(∫ w, v w ∂μ)) := by
  have r := trial_average im iv iT h
  obtain ⟨many,three⟩ := theorem5 dim hg hb line
  exact ⟨fun hd ha l => (many hd ha l).1 _ r,fun hd ha => (three hd ha).1 _ r⟩

end
end Birrell.Five
