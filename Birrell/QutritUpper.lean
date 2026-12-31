module

public import Birrell.QutritScore

/-! Paper 2, Theorem 3, upper bound. First close the exact hypothesis
used by Appendix B. Then allow arbitrary density matrices and effects. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

/-- Discharge the hypothesis from Fit.lean on pure letters and full reflections. -/
theorem qutrit_ceiling : QutritCeiling := by
  intro V H hv hh
  have ps (i : Fin 4) : (colOuter V V i).PosSemidef := by
    let v : M 3 1 := of fun a _ => V a i
    have e : colOuter V V i = v * vᴴ := by
      ext a b : 2
      simp [colOuter,Matrix.mul_apply,v]
    rw [e]
    exact posSemidef_self_mul_conjTranspose v
  exact full_score ps (qutrit_trace hv) hh

variable {X : Fin 4 → M 3 3}

/-- Signed means for mixed letters are still Hermitian and traceless. -/
theorem qutrit_signed_means (hx : ∀ i, (X i).PosSemidef) (ht : ∀ i, (X i).trace = 1/4)
    (j : Fin 3) : (walsh X j).IsHermitian ∧ (walsh X j).trace = 0 := by
  have h (i : Fin 4) := (hx i).isHermitian.eq
  constructor
  · show (walsh X j)ᴴ = walsh X j
    fin_cases j <;> simp [walsh,h]
  · fin_cases j <;> simp [walsh,trace_add,trace_sub,ht]

/-- Optimising all three binary observables in dimension three gives the
sum-of-trace-norms bound in the paper's binary formula. -/
theorem qutrit_trace_norms (hx : ∀ i, (X i).PosSemidef) (ht : ∀ i, (X i).trace = 1/4) :
    (∑ j, traceNorm (walsh X j)) ≤ 9/4 := by
  have h := qutrit_signed_means hx ht
  choose H spec using fun j => qutrit_sign (h j).1 (h j).2
  have lim := full_score hx ht (H := H) fun j => (spec j).1
  simp_rw [fun j => (spec j).2] at lim
  linarith

theorem qutrit_observables (hx : ∀ i, (X i).PosSemidef) (ht : ∀ i, (X i).trace = 1/4)
    {O : Fin 3 → M 3 3} (ho : ∀ j, BinaryObservable (O j)) :
    1/2 + (∑ j, (O j * walsh X j).trace.re)/6 ≤ 7/8 := by
  have e : (∑ j, (O j * walsh X j).trace.re) ≤ ∑ j, traceNorm (walsh X j) :=
    Finset.sum_le_sum fun j _ => trace_le_traceNorm
      (qutrit_signed_means hx ht j).1 (ho j).bounded
  linarith [qutrit_trace_norms hx ht]

/-- The upper bound in Theorem 3, as the mean of the twelve correct
Born probabilities. The state and measurement inputs are unscaled. -/
theorem theorem3_upper {ρ : Fin 4 → M 3 3} {E F : Fin 3 → M 3 3}
    (hρ : ∀ i, (ρ i).PosSemidef) (hn : ∀ i, (ρ i).trace = 1)
    (he : ∀ j, (E j).PosSemidef) (hf : ∀ j, (F j).PosSemidef)
    (ht : ∀ j, E j + F j = 1) : paperSuccess ρ E F ≤ 7/8 := by
  have hx (i : Fin 4) : (withPrior ρ i).PosSemidef :=
    (hρ i).smul (show (0:ℂ) ≤ 1/4 by simp)
  have tr (i : Fin 4) : (withPrior ρ i).trace = 1/4 := by
    rw [withPrior,trace_smul,hn,smul_eq_mul,mul_one]
  rw [paper_success_eq, binarySuccess, born_formula tr ht]
  exact qutrit_observables hx tr (O := fun j => E j - F j) fun j =>
    BinaryEffects.observable ⟨he j,hf j,ht j⟩

/-- The bound survives finite shared randomness. -/
theorem theorem3_finite {α : Type} [Fintype α]
    (w : α → ℝ) (ρ : α → Fin 4 → M 3 3) (E F : α → Fin 3 → M 3 3)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) (hρ : ∀ x i, Density (ρ x i))
    (he : ∀ x j, BinaryEffects (E x j) (F x j)) :
    (∑ x, w x * paperSuccess (ρ x) (E x) (F x)) ≤ 7/8 := by
  have bound (x : α) : paperSuccess (ρ x) (E x) (F x) ≤ 7/8 :=
    theorem3_upper (fun i => (hρ x i).1) (fun i => (hρ x i).2)
      (fun j => (he x j).1) (fun j => (he x j).2.1) (fun j => (he x j).2.2)
  calc
    _ ≤ ∑ x, w x * (7/8) := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (bound x) (hw x)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

end
end Birrell
