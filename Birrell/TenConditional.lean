module

public import Birrell.TenAverage
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

@[expose] public section
set_option autoImplicit false
namespace Birrell.Ten
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp εg εp : ℝ}

open MeasureTheory
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m v T g p : Ω → ℝ}

private theorem cond_affine {ℋ : MeasurableSpace Ω} (hist : ℋ ≤ mΩ) {r s x y : ℝ}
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

/-- A history may be any sub-sigma-algebra of the shared probability
space. The two caps must hold conditionally on that same history. -/
theorem conditional {ℋ : MeasurableSpace Ω} (hist : ℋ ≤ mΩ)
    (dim : d = D+2) (hg : 0 < γ) (ha : a < 1)
    (h : Regime d D a b c) (line : PlaneLine n γ a b) (eg : 0 < ηg) (ep : 0 < ηp)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Trial n d D γ (m i) (v i) (T i) (g i) (p i))
    (cg : ∀ᵐ i ∂μ, μ[g | ℋ] i ≤ εg) (cp : ∀ᵐ i ∂μ, μ[p | ℋ] i ≤ εp) :
    ∀ᵐ i ∂μ, μ[T | ℋ] i ≤ A a b c ηg ηp εg εp + B b ηg*μ[m | ℋ] i + C c ηp*μ[v | ℋ] i := by
  have w := trial.mono fun _ q => pointwise dim hg.le ha h line eg ep q
  unfold A at w
  have u := cond_affine (mΩ:=mΩ) (μ:=μ) hist im iv iT ig ip w
  obtain ⟨nb,nc⟩ := h.nonneg ha
  filter_upwards [u,cg,cp] with i f j k
  exact f.trans (add_le_add (add_le_add (allowance_mono nb nc eg ep j k) le_rfl) le_rfl)

end
end Birrell.Ten
