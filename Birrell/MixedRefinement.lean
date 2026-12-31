module

public import Birrell.DensitySpectrum
public import Birrell.DrawWeights

/-! Refinement of the four density matrices before choosing the input.
The two expectation identities use the very same measurements and
projector as the mixed strategy. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

variable {ι α : Type} [Fintype ι] [Fintype α]

/-- Prior-weighted convex decomposition of all four letters with a common
finite sample space. One sample specifies one pure state for each input. -/
theorem simultaneous_refinement [DecidableEq ι] {ρ : Fin 4 → Matrix ι ι ℂ}
    (hρ : ∀ i, Density (ρ i)) :
    ∃ (v : (Fin 4 → ι) → ℝ) (A : (Fin 4 → ι) → Matrix ι (Fin 4) ℂ),
      (∀ x, 0 ≤ v x) ∧ (∑ x, v x) = 1 ∧ (∀ x, WeightedFour (A x)) ∧
      ∀ i, withPrior ρ i = ∑ x, (v x : ℂ) • pureLetters (A x) i := by
  choose w X spec using fun i => density_spectrum (hρ i)
  let v (x : Fin 4 → ι) := ∏ i, w i (x i)
  let A (x : Fin 4 → ι) : Matrix ι (Fin 4) ℂ := of fun a i => X i a (x i)
  have hw (i : Fin 4) := (spec i).2.1
  refine ⟨v,A,fun x => Finset.prod_nonneg fun i _ => (spec i).1 (x i),
    draw_total w hw,fun x i => (spec i).2.2.1 (x i),?_⟩
  intro i
  ext a b : 2
  rw [withPrior, (spec i).2.2.2 a b, Matrix.sum_apply]
  exact (draw_marginal w hw i (fun k => X i a k * star (X i b k))).symm

omit [Fintype ι] in
/-- Prior-weighted means average exactly under the refinement. -/
theorem refinement_mean {ρ : Fin 4 → Matrix ι ι ℂ}
    {v : α → ℝ} {A : α → Matrix ι (Fin 4) ℂ}
    (mix : ∀ i, withPrior ρ i = ∑ x, (v x : ℂ) • pureLetters (A x) i) :
    meanState ρ = ∑ x, (v x : ℂ) • (A x * (A x)ᴴ) := by
  have e : meanState ρ = ∑ i, withPrior ρ i := by
    rw [meanState, Finset.smul_sum]
    rfl
  rw [e]
  simp_rw [mix]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [← Finset.smul_sum, pure_mean]

theorem refinement_cost {ρ : Fin 4 → Matrix ι ι ℂ}
    {v : α → ℝ} {A : α → Matrix ι (Fin 4) ℂ}
    (hv : ∑ x, v x = 1)
    (mix : ∀ i, withPrior ρ i = ∑ x, (v x : ℂ) • pureLetters (A x) i)
    (P : Matrix ι ι ℂ) :
    projectorCost P (meanState ρ) = ∑ x, v x * projectorCost P (A x * (A x)ᴴ) := by
  rw [refinement_mean mix]
  simp only [projectorCost, Matrix.mul_sum, Matrix.mul_smul, trace_sum,
    trace_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_sub, mul_one, Finset.sum_sub_distrib,hv]

private theorem outcome_average {ρ : Fin 4 → Matrix ι ι ℂ}
    {v : α → ℝ} {σ : α → Fin 4 → Matrix ι ι ℂ}
    (mix : ∀ i, ρ i = ∑ x, (v x : ℂ) • σ x i) (E F : Matrix ι ι ℂ) (j : Fin 3) :
    (E * positiveLetters ρ j + F * negativeLetters ρ j).trace.re =
      ∑ x, v x * (E * positiveLetters (σ x) j + F * negativeLetters (σ x) j).trace.re := by
  have add (i k : Fin 4) : ρ i + ρ k = ∑ x, (v x : ℂ) • (σ x i + σ x k) := by
    simp only [mix, smul_add, Finset.sum_add_distrib]
  have pos : positiveLetters ρ j = ∑ x, (v x : ℂ) • positiveLetters (σ x) j := by
    fin_cases j <;> simp [positiveLetters,add]
  have neg : negativeLetters ρ j = ∑ x, (v x : ℂ) • negativeLetters (σ x) j := by
    fin_cases j <;> simp [negativeLetters,add]
  rw [pos,neg, Matrix.mul_sum, Matrix.mul_sum, ← Finset.sum_add_distrib, trace_sum,
    Complex.re_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Matrix.mul_smul, Matrix.mul_smul, ← smul_add, trace_smul, smul_eq_mul]
    simp [Complex.mul_re]

theorem refinement_score {ρ : Fin 4 → Matrix ι ι ℂ}
    {v : α → ℝ} {A : α → Matrix ι (Fin 4) ℂ}
    (mix : ∀ i, withPrior ρ i = ∑ x, (v x : ℂ) • pureLetters (A x) i)
    (E F : Fin 3 → Matrix ι ι ℂ) :
    binarySuccess ρ E F = ∑ x, v x * bornScore (pureLetters (A x)) E F := by
  unfold binarySuccess bornScore
  simp_rw [fun j => outcome_average (σ := fun x => pureLetters (A x)) mix (E j) (F j) j]
  rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, mul_div_assoc]

end
end Birrell
