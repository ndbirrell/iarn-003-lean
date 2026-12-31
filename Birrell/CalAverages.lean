module

public import Birrell.CalPrepared
public import Birrell.CalTest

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

/-- A physical trial with dynamical certificates. Here G and P denote
the two weighted bounds on population, which can vary with the seed. -/
def Prepared (n d D : ℕ) (γ m v T G P : ℝ) : Prop :=
  ∃ (ρ : Fin 4 → M n n) (E F : Fin 3 → M n n) (L : Fin 4 → M n n)
    (S : M n n) (H σ : Fin D → M n n) (R : M n n)
    (s h : Fin 4 → ℝ) (u k : Fin D → ℝ),
    (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧ Simulated L ∧
    Detector S H σ ∧ IsStarProjection R ∧ R.rank = d ∧
    (∀ i, HasPreparation R (ρ i) (s i) (h i)) ∧ (∀ j, HasPreparation R (σ j) (u j) (k j)) ∧
    m = paperCost S ρ ∧ v = auxError (uniform D) H σ ∧
    T = paperSuccess ρ E F - γ*matchLoss ρ L ∧
    G = allowance (uniform 4) s h ∧ P = allowance (uniform D) u k

theorem preparation_component {m v T g p : ℝ}
    (dim : d = D+2) (hg : 0 < γ) (ha : a < 1)
    (h : Regime d D a b c) (line : PlaneLine n γ a b) (eg : 0 < ηg) (ep : 0 < ηp)
    (q : Prepared n d D γ m v T g p) :
    T ≤ A a b c ηg ηp g p + B b ηg*m+C c ηp*v := by
  obtain ⟨ρ,E,F,L,S,H,σ,R,s,x,u,k,z,l,w,j,r,y,f,i,rfl,rfl,rfl,rfl,rfl⟩ := q
  have hd := h.size
  obtain ⟨nx,ny⟩ := prepared_populations r (by omega) z j.2.2.2 f i
  have g := pointwise dim hg.le ha h line eg ep
    (show Trial n d D γ (paperCost S ρ) (auxError (uniform D) H σ)
        (paperSuccess ρ E F-γ*matchLoss ρ L) (deltaG R ρ) (deltaP R (uniform D) σ) from
      ⟨ρ,E,F,L,S,H,σ,R,z,l,w,j,r,y,rfl,rfl,rfl,rfl,rfl⟩)
  obtain ⟨nb,nc⟩ := h.nonneg ha
  exact g.trans (add_le_add (add_le_add (allowance_mono nb nc eg ep nx ny) le_rfl) le_rfl)

theorem preparation_average {εg εp : ℝ}
    (dim : d = D+2) (hg : 0 < γ) (ha : a < 1)
    (h : Regime d D a b c) (line : PlaneLine n γ a b) (eg : 0 < ηg) (ep : 0 < ηp)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Prepared n d D γ (m i) (v i) (T i) (g i) (p i))
    (cg : (∫ i, g i ∂μ) ≤ εg) (cp : (∫ i, p i ∂μ) ≤ εp) :
    (∫ i, T i ∂μ) ≤ A a b c ηg ηp εg εp + B b ηg*(∫ i, m i ∂μ) + C c ηp*(∫ i, v i ∂μ) := by
  have w := trial.mono fun _ q => preparation_component dim hg ha h line eg ep q
  unfold A at w
  have u := average_affine im iv iT ig ip w
  obtain ⟨nb,nc⟩ := h.nonneg ha
  exact u.trans (add_le_add (add_le_add (allowance_mono nb nc eg ep cg cp) le_rfl) le_rfl)

theorem preparation_conditional {εg εp : ℝ} {ℋ : MeasurableSpace Ω} (hist : ℋ ≤ mΩ)
    (dim : d = D+2) (hg : 0 < γ) (ha : a < 1)
    (h : Regime d D a b c) (line : PlaneLine n γ a b) (eg : 0 < ηg) (ep : 0 < ηp)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Prepared n d D γ (m i) (v i) (T i) (g i) (p i))
    (cg : ∀ᵐ i ∂μ, μ[g | ℋ] i ≤ εg) (cp : ∀ᵐ i ∂μ, μ[p | ℋ] i ≤ εp) :
    ∀ᵐ i ∂μ, μ[T | ℋ] i ≤ A a b c ηg ηp εg εp + B b ηg*μ[m | ℋ] i + C c ηp*μ[v | ℋ] i := by
  have w := trial.mono fun _ q => preparation_component dim hg ha h line eg ep q
  unfold A at w
  have u := cond_affine (mΩ:=mΩ) (μ:=μ) hist im iv iT ig ip w
  obtain ⟨nb,nc⟩ := h.nonneg ha
  filter_upwards [u,cg,cp] with i f j k
  exact f.trans (add_le_add (add_le_add (allowance_mono nb nc eg ep j k) le_rfl) le_rfl)

end
end Birrell.Cal
