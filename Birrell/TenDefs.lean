module

public import Birrell.NineResults

@[expose] public section
set_option autoImplicit false
namespace Birrell.Ten
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp εg εp : ℝ}

/-- Equation (c3). The ambient dimension is separate from the
intended rank d. The qutrit case uses the positive part. -/
def Regime (d D : ℕ) (a b c : ℝ) : Prop :=
  (4 ≤ d ∧ 19/20 ≤ b ∧ c = (D:ℝ)*(1-a)/2) ∨
  (d = 3 ∧ 6 ≤ b ∧ c = max (7/8-a) 0)

theorem Regime.nonneg (h : Regime d D a b c) (ha : a < 1) : 0 ≤ b ∧ 0 ≤ c := by
  rcases h with ⟨_,u,rfl⟩ | ⟨_,u,rfl⟩
  · have := sub_pos.mpr ha
    exact ⟨by linarith,by positivity⟩
  · exact ⟨by linarith,le_max_right _ _⟩

theorem Regime.size (h : Regime d D a b c) : 3 ≤ d := by
  rcases h with ⟨k,_⟩ | ⟨k,_⟩ <;> omega

def A (a b c ηg ηp εg εp : ℝ) := a+b*(2+1/ηg)*εg+c*(2+1/ηp)*εp
def B (b ηg : ℝ) := b*(1+ηg)
def C (c ηp : ℝ) := c*(1+ηp)

/-- The exterior populations are defined on the actual signal, before
compression. The same R appears for the game and all auxiliaries. -/
def deltaG (R : M n n) (ρ : Fin 4 → M n n) := ((1-R)*Lat.avg ρ).trace.re
def deltaP (R : M n n) (π : Fin D → ℝ) (σ : Fin D → M n n) :=
  ∑ j, π j * ((1-R)*σ j).trace.re

/-- A single component of the physical null. The monitor is arbitrary,
and any stochastic output naming from three internal outcomes is allowed.
n is the physical dimension. The common projector has rank d. -/
def Trial (n d D : ℕ) (γ m v T g p : ℝ) : Prop :=
  ∃ (ρ : Fin 4 → M n n) (E F : Fin 3 → M n n) (L : Fin 4 → M n n)
    (S : M n n) (H σ : Fin D → M n n) (R : M n n),
    (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧ Simulated L ∧
    Detector S H σ ∧ IsStarProjection R ∧ R.rank = d ∧
    m = paperCost S ρ ∧ v = auxError (uniform D) H σ ∧
    T = paperSuccess ρ E F - γ*matchLoss ρ L ∧ g = deltaG R ρ ∧ p = deltaP R (uniform D) σ

theorem avg_density {ρ : Fin 4 → M n n} (h : ∀ i, Density (ρ i)) : Density (Lat.avg ρ) := by
  have e := gameMean_density (p:=fun _ => 1/4) (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_four]) h
  simpa [Lat.avg,gameMean,Finset.smul_sum] using e

theorem exterior {ρ : M n n} (h : Density ρ) (R : M n n) :
    projectorCost R ρ = ((1-R)*ρ).trace.re := by
  rw [projectorCost,Matrix.sub_mul,Matrix.one_mul,trace_sub,h.2,Complex.sub_re,Complex.one_re]

theorem deltaG_eq {ρ : Fin 4 → M n n} (h : ∀ i, Density (ρ i)) (R : M n n) :
    deltaG R ρ = paperCost R ρ :=
  (exterior (avg_density h) R).symm.trans (cost_of_mean ρ R)

end
end Birrell.Ten
