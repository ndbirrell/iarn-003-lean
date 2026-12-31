module

public import Birrell.CalDynamics

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}

open Ten MeasureTheory

variable {R ρ : M n n} {s h : ℝ}

theorem HasPreparation.nonneg (prep : HasPreparation R ρ s h) (r : IsStarProjection R) :
    0 ≤ s+h := by
  obtain ⟨ι,f,i,T,H,ψ,ht,_,c,herm,evol,unit,start,hi,cap⟩ := prep
  exact (norm_nonneg _).trans (exterior_amplitude
    (extended_proj r) ht c herm evol unit start hi cap)

/-- Apply the letter weights before taking any expectation over the seed. -/
def allowance (π s h : Fin D → ℝ) :=
  ∑ j, π j * min 1 ((s j+h j)^2)

theorem weighted {π s h : Fin D → ℝ} {σ : Fin D → M n n} (r : IsStarProjection R)
    (prior : Prior π) (q : ∀ i, Density (σ i))
    (prep : ∀ i, HasPreparation R (σ i) (s i) (h i)) :
    deltaP R π σ ≤ allowance π s h := by
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (prior.1 j).le
  rw [← exterior (q j)]
  exact (prep j).bound r

theorem uniform_bound {π s h : Fin D → ℝ} {σ : Fin D → M n n} {u : ℝ}
    (r : IsStarProjection R) (prior : Prior π)
    (prep : ∀ i, HasPreparation R (σ i) (s i) (h i))
    (cap : ∀ i, s i+h i ≤ u) :
    allowance π s h ≤ u^2 := by
  have one : ∑ j, π j*u^2 = u^2 := by rw [← Finset.sum_mul,prior.2.2,one_mul]
  refine le_trans ?_ one.le
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (pow_le_pow_left₀ ((prep i).nonneg r) (cap i) 2)) (prior.1 i).le

theorem game_weights (ρ : Fin 4 → M n n) : deltaG R ρ = deltaP R (uniform 4) ρ := by
  simp [deltaG,Lat.avg,trace_smul,trace_sum,smul_eq_mul,
    Complex.mul_re,Complex.re_sum,deltaP,uniform,Finset.mul_sum,div_eq_mul_inv]

theorem prepared_populations {ρ : Fin 4 → M n n} {σ : Fin D → M n n}
    {s h : Fin 4 → ℝ} {u k : Fin D → ℝ} (r : IsStarProjection R) (hd : 0 < D)
    (a : ∀ i, Density (ρ i)) (b : ∀ j, Density (σ j))
    (g : ∀ i, HasPreparation R (ρ i) (s i) (h i))
    (p : ∀ j, HasPreparation R (σ j) (u j) (k j)) :
    deltaG R ρ ≤ allowance (uniform 4) s h ∧ deltaP R (uniform D) σ ≤ allowance (uniform D) u k :=
  ⟨(game_weights ρ).le.trans (weighted r (uniform_prior (by decide)) a g),
    weighted r (uniform_prior hd) b p⟩

theorem design_caps {ρ : Fin 4 → M n n} {σ : Fin 1 → M n n}
    {s h : Fin 4 → ℝ} {u k : Fin 1 → ℝ} (r : IsStarProjection R)
    (a : ∀ i, Density (ρ i)) (b : ∀ j, Density (σ j))
    (g : ∀ i, HasPreparation R (ρ i) (s i) (h i))
    (p : ∀ j, HasPreparation R (σ j) (u j) (k j))
    (cg : ∀ i, s i+h i ≤ 0.001) (cp : ∀ j, u j+k j ≤ 0.01) :
    deltaG R ρ ≤ 0.000001 ∧ deltaP R (uniform 1) σ ≤ 0.0001 := by
  obtain ⟨x,y⟩ := prepared_populations r (by decide) a b g p
  exact ⟨x.trans ((uniform_bound r (uniform_prior (by decide)) g cg).trans_eq (by norm_num)),
    y.trans ((uniform_bound r (uniform_prior (by decide)) p cp).trans_eq (by norm_num))⟩

end
end Birrell.Cal
