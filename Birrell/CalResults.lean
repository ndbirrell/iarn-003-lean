module

public import Birrell.CalBlind
public import Birrell.CalSwitch
public import Birrell.CalChannel
public import Birrell.CalAverages
public import Birrell.CalMarginals

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}

open Ten
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m v T g p : Ω → ℝ}

/-- The audit design in the example uses the actual audit failure rates
in slots five and six. One quarter of L is the match probability. -/
theorem audit_design (hn : 3 ≤ n)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Audited n 3 1 0.4 0.8 (m i) (v i) (T i) (g i) (p i))
    {s L : ℝ} (score : (∫ i, T i ∂μ) = s-0.4*L) :
    let losses : Fin 6 → ℝ :=
      ![1-s,L/4,∫ i, m i ∂μ,∫ i, v i ∂μ,∫ i, g i ∂μ,∫ i, p i ∂μ]
    audited.threshold ≤ ∑ i, audited.weight i * losses i := by
  have r : Regime 3 1 0.782435 6.028 0.092565 :=
    Or.inr ⟨rfl,by norm_num,by norm_num [max_def]⟩
  have q := trusted_audit rfl (by norm_num) (by norm_num) r (Nine.design3_line (by omega))
    (by norm_num : (0:ℝ)<0.15) (by norm_num : (0:ℝ)<0.2)
    (by norm_num : (0:ℝ)<0.8) (by norm_num) im iv iT ig ip trial
  rw [score] at q
  unfold B C at q
  norm_num [audited,Fin.sum_univ_succ,B,C]
  linarith only [q]

/-- Analogous check for the four-branch design. This comparison needs
both exterior allowances, which the persistent high regime violates
in its game component. -/
theorem revised_design (hn : 3 ≤ n)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Trial n 3 1 0.4 (m i) (v i) (T i) (g i) (p i))
    (cg : (∫ i, g i ∂μ) ≤ 0.000001) (cp : (∫ i, p i ∂μ) ≤ 0.0001)
    {s L : ℝ} (score : (∫ i, T i ∂μ) = s-0.4*L) :
    let losses : Fin 4 → ℝ := ![1-s,L/4,∫ i, m i ∂μ,∫ i, v i ∂μ]
    revised.threshold ≤ ∑ i, revised.weight i * losses i := by
  have q := Ten.design3 hn im iv iT ig ip trial cg cp
  rw [score] at q
  norm_num [revised,Fin.sum_univ_succ,A,B,C]
  linarith only [q]

end
end Birrell.Cal
