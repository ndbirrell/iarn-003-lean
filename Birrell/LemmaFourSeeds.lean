module

public import Birrell.ComparisonGame
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Comparison constructions in Appendix B. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

open MeasureTheory Filter

/-- The three displayed inequalities and both lines at slope 13/8. -/
def FitLines (p q : ℝ) : Prop :=
  p ≤ 895775/1000000 + 19/20*q ∧ p ≤ 88975/100000 + 9/8*q ∧
  p ≤ 7/8 + 6*q ∧ p ≤ 88975/100000 + 13/8*q ∧ p ≤ 888238/1000000 + 13/8*q

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem mean_affine {p q : Ω → ℝ} {a b : ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ)
    (h : ∀ᵐ x ∂μ, p x ≤ a + b*q x) :
    (∫ x, p x ∂μ) ≤ a + b*(∫ x, q x ∂μ) := by
  have ha : Integrable (fun _ : Ω => a) μ := integrable_const _
  have ht := integral_mono_ae hp (ha.add (hq.const_mul b)) h
  simp only [Pi.add_apply] at ht
  rw [integral_add ha (hq.const_mul b),integral_const_mul,integral_const] at ht
  simpa using ht

theorem FitLines.mean {p q : Ω → ℝ} (hp : Integrable p μ) (hq : Integrable q μ)
    (h : ∀ᵐ x ∂μ, FitLines (p x) (q x)) :
    FitLines (∫ x, p x ∂μ) (∫ x, q x ∂μ) :=
  ⟨mean_affine hp hq (h.mono fun _ e => e.1),
    mean_affine hp hq (h.mono fun _ e => e.2.1),
    mean_affine hp hq (h.mono fun _ e => e.2.2.1),
    mean_affine hp hq (h.mono fun _ e => e.2.2.2.1),
    mean_affine hp hq (h.mono fun _ e => e.2.2.2.2)⟩

/-- Lemma 4 for arbitrary shared randomness. No choice of optimal
projector or pure refinement needs to be measurable. -/
theorem lemma4_average {κ : Ω → Type} [∀ x, Fintype (κ x)] [∀ x, DecidableEq (κ x)]
    (ρ : ∀ x, Fin 4 → Matrix (κ x) (κ x) ℂ) (P : ∀ x, Matrix (κ x) (κ x) ℂ)
    (E F : ∀ x, Fin 3 → Matrix (κ x) (κ x) ℂ)
    (hρ : ∀ᵐ x ∂μ, ∀ i, Density (ρ x i)) (hp : ∀ᵐ x ∂μ, IsStarProjection (P x))
    (hr : ∀ᵐ x ∂μ, (P x).rank ≤ 3) (he : ∀ᵐ x ∂μ, ∀ j, BinaryEffects (E x j) (F x j))
    (ip : Integrable (fun x => paperSuccess (ρ x) (E x) (F x)) μ)
    (iq : Integrable (fun x => paperCost (P x) (ρ x)) μ) :
    FitLines (∫ x, paperSuccess (ρ x) (E x) (F x) ∂μ)
      (∫ x, paperCost (P x) (ρ x) ∂μ) := by
  apply FitLines.mean ip iq
  filter_upwards [hρ,hp,hr,he] with x hρx hpx hrx hex
  rw [paper_success_eq,paper_cost_eq]
  exact appendix_bounds (mixed_reduced hρx hpx hrx hex)

theorem FitLines.penalize {p q L γ : ℝ} (h : FitLines p q) (hL : 0 ≤ L)
    (hg : 0 ≤ γ) : FitLines (p - γ*L) q := by
  have e := sub_le_self p (mul_nonneg hg hL)
  exact ⟨e.trans h.1,e.trans h.2.1,e.trans h.2.2.1,e.trans h.2.2.2.1,e.trans h.2.2.2.2⟩


end
end Birrell
