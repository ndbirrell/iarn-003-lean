module

public import Birrell.ComparisonFamilies
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Comparison constructions in Appendix B. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

open Filter Topology

theorem B8_right_derivative : HasDerivWithinAt isolated (5/2) (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO]
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have hs : ∀ᶠ q : ℝ in 𝓝[Set.Ici (0:ℝ)] 0, q < min (1/4) (ε/128) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min (by norm_num) (by positivity)))
  filter_upwards [self_mem_nhdsWithin,hs] with q hq h
  change 0 ≤ q at hq
  obtain ⟨hi,he⟩ := lt_min_iff.mp h
  obtain ⟨lo,up⟩ := B8_remainder hq hi.le
  rw [example_prices.2.2.2,sub_zero,smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hq,
    abs_of_nonpos (by linarith only [lo] : isolated q - 7/8 - q*(5/2) ≤ 0)]
  nlinarith [mul_le_mul_of_nonneg_left he.le hq]

theorem comparison_slope (hc : 4 ≤ Fintype.card ι) (b : ℝ)
    (majorant : ∀ q p : ℝ, ComparisonWitness ι q p → p ≤ 7/8+b*q) :
    5/2 ≤ b :=
  necessary_slope b fun _ lo hi => majorant _ _ (B8_attainment hc lo hi)

end
end Birrell
