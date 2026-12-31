module

public import Birrell.TenAverage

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

/-- Revised three-level coefficients with the exact input decimals.
The actual physical dimension can exceed three. -/
theorem design3 (hn : 3 ≤ n)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Trial n 3 1 0.4 (m i) (v i) (T i) (g i) (p i))
    (cg : (∫ i, g i ∂μ) ≤ 0.000001) (cp : (∫ i, p i ∂μ) ≤ 0.0001) :
    (∫ i, T i ∂μ) ≤ 1173850841/1500000000 +
      6.75136*(∫ i, m i ∂μ) + 0.1092267*(∫ i, v i ∂μ) := by
  have r : Regime 3 1 0.782435 6.028 0.092565 :=
    Or.inr ⟨rfl,by norm_num,by norm_num [max_def]⟩
  have t := proposition10 rfl (by norm_num) (by norm_num) r (Nine.design3_line (by omega))
    (by norm_num : (0:ℝ)<0.12) (by norm_num : (0:ℝ)<0.18) im iv iT ig ip trial cg cp
  unfold A B C at t
  linarith only [t]

/-- Revised eight-level coefficients, also derived from a plane line
in the full physical space. -/
theorem design8 (hn : 8 ≤ n)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Trial n 8 6 0.4 (m i) (v i) (T i) (g i) (p i))
    (cg : (∫ i, g i ∂μ) ≤ 0.000001) (cp : (∫ i, p i ∂μ) ≤ 0.000001) :
    (∫ i, T i ∂μ) ≤ 30289122496741/38700000000000 +
      4.42213*(∫ i, m i ∂μ) + 0.680260245*(∫ i, v i ∂μ) := by
  have r : Regime 8 6 0.782595 4.057 0.652215 :=
    Or.inl ⟨by decide,by norm_num,by norm_num⟩
  have t := proposition10 rfl (by norm_num) (by norm_num) r (Nine.design8_line (by omega))
    (by norm_num : (0:ℝ)<0.09) (by norm_num : (0:ℝ)<0.043) im iv iT ig ip trial cg cp
  unfold A B C at t
  linarith only [t]

end
end Birrell.Ten
