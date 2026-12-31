module

public import Birrell.CalAudit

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
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m v T g p : Ω → ℝ}

theorem cond_affine {ℋ : MeasurableSpace Ω} (hist : ℋ ≤ mΩ) {r s x y : ℝ}
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (h : ∀ᵐ i ∂μ, T i ≤ a+r*g i+s*p i+x*m i+y*v i) :
    ∀ᵐ i ∂μ, μ[T | ℋ] i ≤ a+r*μ[g | ℋ] i+s*μ[p | ℋ] i+x*μ[m | ℋ] i+y*μ[v | ℋ] i := by
  have ia := integrable_const (μ:=μ) a
  have gr : Integrable (r • g) μ := ig.const_mul r
  have ps : Integrable (s • p) μ := ip.const_mul s
  have mx : Integrable (x • m) μ := im.const_mul x
  have vy : Integrable (y • v) μ := iv.const_mul y
  have ga := ia.add gr
  have pa := ga.add ps
  have ma := pa.add mx
  have w := condExp_mono (m:=ℋ) iT (ma.add vy) h
  filter_upwards [w,condExp_add ma vy ℋ,condExp_add pa mx ℋ,condExp_add ga ps ℋ,
    condExp_add ia gr ℋ,condExp_smul (μ:=μ) r g ℋ,condExp_smul (μ:=μ) s p ℋ,
    condExp_smul (μ:=μ) x m ℋ,condExp_smul (μ:=μ) y v ℋ] with i u j k l f g' p' m' v'
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at j k l f g' p' m' v'
  rw [j,k,l,f,condExp_const hist,g',p',m',v'] at u
  exact u


/-- Appendix F, equation (audittest), with the same random seed for
the regular and audit trials. No measurable choice of projectors is
needed because the comparison is made before taking the expectation. -/
theorem trusted_audit (dim : d = D+2) (hg : 0 < γ) (ha : a < 1)
    (h : Regime d D a b c) (line : PlaneLine n γ a b) (eg : 0 < ηg) (ep : 0 < ηp)
    (hk : 0 < κ) (_cap : κ ≤ 1)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Audited n d D γ κ (m i) (v i) (T i) (g i) (p i)) :
    (∫ i, T i ∂μ) ≤ a+B b ηg*(∫ i, m i ∂μ)+C c ηp*(∫ i, v i ∂μ)+
      b*(2+1/ηg)/κ*(∫ i, g i ∂μ)+c*(2+1/ηp)/κ*(∫ i, p i ∂μ) :=
  average_affine ig ip iT im iv
    (trial.mono fun _ q => audit_component dim hg ha h line eg ep hk q)

/-- Conditional formulation for a start following a recorded history. -/
theorem conditional_audit {ℋ : MeasurableSpace Ω} (hist : ℋ ≤ mΩ)
    (dim : d = D+2) (hg : 0 < γ) (ha : a < 1)
    (h : Regime d D a b c) (line : PlaneLine n γ a b) (eg : 0 < ηg) (ep : 0 < ηp)
    (hk : 0 < κ) (_cap : κ ≤ 1)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Audited n d D γ κ (m i) (v i) (T i) (g i) (p i)) :
    ∀ᵐ i ∂μ, μ[T | ℋ] i ≤ a+B b ηg*μ[m | ℋ] i+C c ηp*μ[v | ℋ] i+
      b*(2+1/ηg)/κ*μ[g | ℋ] i+c*(2+1/ηp)/κ*μ[p | ℋ] i :=
  cond_affine (mΩ:=mΩ) (μ:=μ) hist ig ip iT im iv
    (trial.mono fun _ q => audit_component dim hg ha h line eg ep hk q)

end
end Birrell.Cal
