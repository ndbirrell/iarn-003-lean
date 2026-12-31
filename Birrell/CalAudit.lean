module

public import Birrell.TenResults

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}

open Ten

def Certified (d : ℕ) (κ : ℝ) (Z : M n n) : Prop :=
  ∃ R : M n n, IsStarProjection R ∧ R.rank=d ∧ (Z-(κ:ℂ) • (1-R)).PosSemidef

def gameFlag (Z : M n n) (ρ : Fin 4 → M n n) := (Z*Lat.avg ρ).trace.re
def auxFlag (Z : M n n) (π : Fin D → ℝ) (σ : Fin D → M n n) :=
  ∑ j, π j * (Z*σ j).trace.re

/-- Both audit branches use the same failure effect Z, with invalid
outcomes included, and the same preparations as the ordinary branches. -/
def Audited (n d D : ℕ) (γ κ m v T g p : ℝ) : Prop :=
  ∃ (ρ : Fin 4 → M n n) (E F : Fin 3 → M n n) (L : Fin 4 → M n n)
    (S : M n n) (H σ : Fin D → M n n) (Z : M n n),
    (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧ Simulated L ∧
    Detector S H σ ∧ Z.PosSemidef ∧ (1-Z).PosSemidef ∧ Certified d κ Z ∧
    m = paperCost S ρ ∧ v = auxError (uniform D) H σ ∧
    T = paperSuccess ρ E F - γ*matchLoss ρ L ∧ g = gameFlag Z ρ ∧ p = auxFlag Z (uniform D) σ

theorem sensitivity {Z R ρ : M n n} (h : (Z-(κ:ℂ) • (1-R)).PosSemidef) (q : Density ρ) :
    κ*((1-R)*ρ).trace.re ≤ (Z*ρ).trace.re := by
  have f := pairing_nonneg h q.1
  rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at f
  exact sub_nonneg.mp f

theorem populations {Z R : M n n} {ρ : Fin 4 → M n n} {σ : Fin D → M n n}
    {π : Fin D → ℝ} (hp : Prior π) (h : (Z-(κ:ℂ) • (1-R)).PosSemidef)
    (r : ∀ i, Density (ρ i)) (s : ∀ j, Density (σ j)) :
    κ*deltaG R ρ ≤ gameFlag Z ρ ∧ κ*deltaP R π σ ≤ auxFlag Z π σ := by
  refine ⟨sensitivity h (avg_density r),?_⟩
  rw [deltaP,Finset.mul_sum,auxFlag]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sensitivity h (s j)) (hp.1 j).le

variable {m v T g p : ℝ}

theorem audit_component (dim : d = D+2) (hg : 0 < γ) (ha : a < 1)
    (h : Regime d D a b c) (line : PlaneLine n γ a b) (eg : 0 < ηg) (ep : 0 < ηp)
    (hk : 0 < κ) (trial : Audited n d D γ κ m v T g p) :
    T ≤ a+B b ηg*m+C c ηp*v+b*(2+1/ηg)/κ*g+c*(2+1/ηp)/κ*p := by
  obtain ⟨ρ,E,F,L,S,H,σ,Z,r,f,l,w,_,_,⟨R,j,k,z⟩,rfl,rfl,rfl,rfl,rfl⟩ := trial
  have hd := h.size
  obtain ⟨x,y⟩ := populations (uniform_prior (by omega)) z r w.2.2.2
  have q := pointwise dim hg.le ha h line eg ep
    (show Trial n d D γ (paperCost S ρ) (auxError (uniform D) H σ)
        (paperSuccess ρ E F-γ*matchLoss ρ L) (deltaG R ρ) (deltaP R (uniform D) σ) from
      ⟨ρ,E,F,L,S,H,σ,R,r,f,l,w,j,k,rfl,rfl,rfl,rfl,rfl⟩)
  obtain ⟨nb,nc⟩ := h.nonneg ha
  have u := mul_le_mul_of_nonneg_left ((le_div_iff₀' hk).mpr x)
    (by positivity : 0 ≤ b*(2+1/ηg))
  have t := mul_le_mul_of_nonneg_left ((le_div_iff₀' hk).mpr y)
    (by positivity : 0 ≤ c*(2+1/ηp))
  unfold A at q
  simp only [div_eq_mul_inv] at q u t ⊢
  linarith only [q,u,t]

end
end Birrell.Cal
