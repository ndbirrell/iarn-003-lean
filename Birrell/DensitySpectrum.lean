module

public import Birrell.GeometricReduction

/-! Spectral refinement in the ambient space. The input density matrices
have trace one. The output columns already include the square root of
the prior probability of their letter. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder
noncomputable section

variable {ι : Type} [Fintype ι]

def Density (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

def withPrior (ρ : Fin 4 → Matrix ι ι ℂ) (i : Fin 4) : Matrix ι ι ℂ :=
  (1/4 : ℂ) • ρ i

def meanState (ρ : Fin 4 → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1/4 : ℂ) • ∑ i, ρ i

def binarySuccess (ρ : Fin 4 → Matrix ι ι ℂ) (E F : Fin 3 → Matrix ι ι ℂ) : ℝ :=
  bornScore (withPrior ρ) E F

variable [DecidableEq ι]

/-- A single spectral draw. Every output column has squared norm 1/4,
including eigenvectors whose sampling probability is zero. -/
theorem density_spectrum {ρ : Matrix ι ι ℂ} (h : Density ρ) :
    ∃ (w : ι → ℝ) (X : Matrix ι ι ℂ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, ∑ a, Complex.normSq (X a i) = 1/4) ∧
      ∀ a b, ((1/4 : ℂ) • ρ) a b = ∑ i, (w i : ℂ) * (X a i * star (X b i)) := by
  let d := h.1.isHermitian.eigenvalues
  let V := h.1.isHermitian.eigenvectorUnitary
  let W : Matrix ι ι ℂ := V
  let X := (1/2 : ℂ) • W
  have rep : ρ = spectralMat V d := spectral_rep h.1.isHermitian
  refine ⟨d,X,h.1.eigenvalues_nonneg,?_,?_,?_⟩
  · have e := h.2
    rw [rep, spectral_trace] at e
    simpa using congrArg Complex.re e
  · have gram : Xᴴ * X = (1/4 : ℂ) • (1 : Matrix ι ι ℂ) := by
      unfold X
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show Wᴴ * W = 1 from V.property.1]
      norm_num
    intro i
    have e := congrArg (fun B : Matrix ι ι ℂ => (B i i).re) gram
    simpa [Matrix.mul_apply, Complex.star_def, Complex.re_sum,
      ← Complex.normSq_eq_conj_mul_self] using e
  · intro a b
    rw [rep, spectralMat, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => arg 2; rw [Matrix.mul_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [X, W, Matrix.mul_diagonal]
    ring

end
end Birrell
