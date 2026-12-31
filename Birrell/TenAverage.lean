module

public import Birrell.TenComponent

@[expose] public section
set_option autoImplicit false
namespace Birrell.Ten
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp εg εp : ℝ}

theorem allowance_mono {x y : ℝ} (nb : 0 ≤ b) (nc : 0 ≤ c) (eg : 0 < ηg) (ep : 0 < ηp)
    (g : x ≤ εg) (p : y ≤ εp) : A a b c ηg ηp x y ≤ A a b c ηg ηp εg εp :=
  add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left g (by positivity)))
    (mul_le_mul_of_nonneg_left p (by positivity))

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m v T g p : Ω → ℝ}

theorem average_affine {r s x y : ℝ}
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (h : ∀ᵐ i ∂μ, T i ≤ a+r*g i+s*p i+x*m i+y*v i) :
    (∫ i, T i ∂μ) ≤ a+r*(∫ i, g i ∂μ)+s*(∫ i, p i ∂μ)+x*(∫ i, m i ∂μ)+y*(∫ i, v i ∂μ) := by
  have ga : Integrable (fun i => a+r*g i) μ := (integrable_const (μ:=μ) a).add (ig.const_mul r)
  have pa : Integrable (fun i => a+r*g i+s*p i) μ := ga.add (ip.const_mul s)
  have ma : Integrable (fun i => a+r*g i+s*p i+x*m i) μ := pa.add (im.const_mul x)
  have t := integral_mono_ae iT (ma.add (iv.const_mul y)) h
  simp only [Pi.add_apply] at t
  rw [integral_add ma (iv.const_mul y),integral_add pa (im.const_mul x),
    integral_add ga (ip.const_mul s),integral_add (integrable_const a) (ig.const_mul r)] at t
  simpa only [integral_const_mul,integral_const,probReal_univ,one_smul] using t

/-- The projector, the strategy, and even the finite ambient dimension
can depend on the seed. A common line must hold in the physical spaces. -/
theorem varying_dimension (dim : d = D+2) (hg : 0 ≤ γ) (ha : a < 1)
    (h : Regime d D a b c) (eg : 0 < ηg) (ep : 0 < ηp)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, ∃ n : ℕ, PlaneLine n γ a b ∧ Trial n d D γ (m i) (v i) (T i) (g i) (p i))
    (cg : (∫ i, g i ∂μ) ≤ εg) (cp : (∫ i, p i ∂μ) ≤ εp) :
    (∫ i, T i ∂μ) ≤ A a b c ηg ηp εg εp + B b ηg*(∫ i, m i ∂μ) + C c ηp*(∫ i, v i ∂μ) := by
  have w : ∀ᵐ i ∂μ, T i ≤ A a b c ηg ηp (g i) (p i)+B b ηg*m i+C c ηp*v i := by
    filter_upwards [trial] with i hi
    obtain ⟨n,l,q⟩ := hi
    exact pointwise dim hg ha h l eg ep q
  unfold A at w
  have f := average_affine im iv iT ig ip w
  obtain ⟨nb,nc⟩ := h.nonneg ha
  exact f.trans (add_le_add (add_le_add (allowance_mono nb nc eg ep cg cp) le_rfl) le_rfl)

/-- Paper 2, Proposition 10. Uniform auxiliary labels and one common
rank-d projector per realization. Only the exterior means are bounded.
The line hypothesis is in the physical dimension n. -/
theorem proposition10 (dim : d = D+2) (hg : 0 < γ) (ha : a < 1)
    (h : Regime d D a b c) (line : PlaneLine n γ a b) (eg : 0 < ηg) (ep : 0 < ηp)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Trial n d D γ (m i) (v i) (T i) (g i) (p i))
    (cg : (∫ i, g i ∂μ) ≤ εg) (cp : (∫ i, p i ∂μ) ≤ εp) :
    (∫ i, T i ∂μ) ≤ A a b c ηg ηp εg εp + B b ηg*(∫ i, m i ∂μ) + C c ηp*(∫ i, v i ∂μ) :=
  varying_dimension dim hg.le ha h eg ep im iv iT ig ip (trial.mono fun _ q => ⟨n,line,q⟩) cg cp

end
end Birrell.Ten
