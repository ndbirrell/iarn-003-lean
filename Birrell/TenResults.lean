module

public import Birrell.TenConditional
public import Birrell.TenDesigns
public import Birrell.TenExtra

@[expose] public section
set_option autoImplicit false
namespace Birrell.Ten
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp εg εp : ℝ}

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m v T g p : Ω → ℝ}

/-- Proposition 10 written directly in the manuscript's parameters.
The exclusion setting is subject to the three-outcome null
encoded in Trial. In particular, the common rank-d projector may vary
from seed to seed. -/
theorem robust (dim : d = D+2) (hg : 0 < γ) (ha : a < 1)
    (line : PlaneLine n γ a b)
    (cases : (4 ≤ d ∧ 0.95 ≤ b ∧ c = (D:ℝ)*(1-a)/2) ∨
      (d = 3 ∧ 6 ≤ b ∧ c = max (7/8-a) 0))
    (eg : 0 < ηg) (ep : 0 < ηp)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Trial n d D γ (m i) (v i) (T i) (g i) (p i))
    (cg : (∫ i, g i ∂μ) ≤ εg) (cp : (∫ i, p i ∂μ) ≤ εp) :
    (∫ i, T i ∂μ) ≤ a+b*(2+1/ηg)*εg+c*(2+1/ηp)*εp +
      b*(1+ηg)*(∫ i, m i ∂μ) + c*(1+ηp)*(∫ i, v i ∂μ) := by
  rw [show (0.95:ℝ)=19/20 by norm_num] at cases
  exact proposition10 dim hg ha cases line eg ep im iv iT ig ip trial cg cp

end
end Birrell.Ten
