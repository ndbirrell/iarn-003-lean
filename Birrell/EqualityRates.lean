module

public import Birrell.QutritDecoding

/-! Keep the original measurements separate from the auxiliary spectral
signings. The score at equality forces the auxiliary projectors to attain
the same optimum, even when some signed means might have a kernel. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

/-- Four unscaled letters. F is the effect for the negative answer. -/
def rayBias (F : Fin 3 → M 3 3) (ρ : Fin 4 → M 3 3) : ℝ :=
  -(∑ j, (F j * walsh ρ j).trace.re)

variable {ρ : Fin 4 → M 3 3} {E F : Fin 3 → M 3 3}

theorem prior_walsh (ρ : Fin 4 → M 3 3) (j : Fin 3) :
    walsh (withPrior ρ) j = (1/4 : ℂ) • walsh ρ j := by
  fin_cases j <;> simp [withPrior,walsh,smul_add,smul_sub]

theorem prior_density (hρ : ∀ i, Density (ρ i)) (i : Fin 4) :
    (withPrior ρ i).PosSemidef ∧ (withPrior ρ i).trace = 1/4 := by
  refine ⟨(hρ i).1.smul (show (0:ℂ) ≤ 1/4 by simp),?_⟩
  rw [withPrior,trace_smul,(hρ i).2,smul_eq_mul,mul_one]

theorem bias_score (hρ : ∀ i, Density (ρ i)) (he : ∀ j, BinaryEffects (E j) (F j)) :
    paperSuccess ρ E F = 1/2 + rayBias F ρ / 12 := by
  have h := prior_density hρ
  rw [paper_success_eq, binarySuccess, born_formula (fun i => (h i).2) (fun j => (he j).2.2)]
  have step (j : Fin 3) :
      ((E j - F j) * walsh (withPrior ρ) j).trace.re =
      -(F j * walsh ρ j).trace.re / 2 := by
    have ht := (qutrit_signed_means (fun i => (h i).1) (fun i => (h i).2) j).2
    have eq : E j - F j = 1 - (2:ℂ) • F j := by rw [← (he j).2.2]; module
    rw [eq, Matrix.sub_mul, Matrix.one_mul, trace_sub, ht, Matrix.smul_mul, prior_walsh,
      Matrix.mul_smul,trace_smul,trace_smul]
    norm_num [Complex.mul_re]
    ring
  simp_rw [step]
  rw [← Finset.sum_div, Finset.sum_neg_distrib, rayBias]
  ring

/-- At success 7/8 there is no slack in the optimisation over binary
observables. The sign choice here need not be the original readout. -/
theorem optimal_rays (hρ : ∀ i, Density (ρ i)) (he : ∀ j, BinaryEffects (E j) (F j))
    (eq : paperSuccess ρ E F = 7/8) :
    ∃ (P : Fin 3 → M 3 3) (e : Fin 3 → ℝ),
      (∀ j, RayProjector (P j)) ∧ (∀ j, e j = 1 ∨ e j = -1) ∧
      (∑ j, e j * (P j * walsh (withPrior ρ) j).trace.re) = 9/8 := by
  have hx (i : Fin 4) := (prior_density hρ i).1
  have ht (i : Fin 4) := (prior_density hρ i).2
  have h := qutrit_signed_means hx ht
  have lim : (∑ j, ((E j - F j) * walsh (withPrior ρ) j).trace.re) ≤
      ∑ j, traceNorm (walsh (withPrior ρ) j) :=
    Finset.sum_le_sum fun j _ => trace_le_traceNorm (h j).1 (he j).observable.bounded
  rw [paper_success_eq, binarySuccess, born_formula ht (fun j => (he j).2.2)] at eq
  have sharp : (∑ j, traceNorm (walsh (withPrior ρ) j)) = 9/4 :=
    le_antisymm (qutrit_trace_norms hx ht) (by linarith)
  choose H spec using fun j => qutrit_sign (h j).1 (h j).2
  choose v e sign using fun j => full_column (spec j).1
  let P (j : Fin 3) := v j * (v j)ᴴ
  refine ⟨P,e,fun j => ⟨v j,(sign j).2.1,rfl⟩,fun j => (sign j).1,?_⟩
  have step (j : Fin 3) : traceNorm (walsh (withPrior ρ) j) =
      2 * (e j * (P j * walsh (withPrior ρ) j).trace.re) := by
    rw [← (spec j).2, (sign j).2.2,Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul,trace_smul,trace_sub,trace_smul,(h j).2]
    simp [P,Complex.mul_re]
    ring
  simp_rw [step] at sharp
  rw [← Finset.mul_sum] at sharp
  linarith

end
end Birrell
