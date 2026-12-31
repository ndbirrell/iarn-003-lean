module

public import Birrell.DecodeMargin
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open MeasureTheory Filter
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Fin 3 → ℝ} {c : Ω → ℝ}

def avg (μ : Measure Ω) (v : Ω → Fin 3 → ℝ) (j : Fin 3) := ∫ w, v w j ∂μ

theorem average_bound {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (iv : ∀ j, Integrable (fun w => v w j) μ) (ic : Integrable c μ)
    (cost : (∫ w, c w ∂μ) ≤ e)
    (h : ∀ u, ∀ᵐ w ∂μ, 0 ≤ margin e u (v w) (c w)) :
    (∑ j, (avg μ v j)^2) ≤ S e ∧ (∑ j, avg μ v j)/3 ≤ C e ∧
    ((∑ j, avg μ v j)/3 = C e → ∀ᵐ w ∂μ, margin e (fun _ => C e) (v w) (c w) = 0) := by
  have aux (u : Fin 3 → ℝ) :
      0 ≤ margin e u (avg μ v) e ∧ (margin e u (avg μ v) e = 0 →
        ∀ᵐ w ∂μ, margin e u (v w) (c w) = 0) := by
    have it (j) (_ : j ∈ Finset.univ) := (iv j).const_mul (u j)
    have ia : Integrable (fun w => S e + (∑ j, (u j)^2) - 2*(∑ j, u j*v w j)) μ := (integrable_const (S e + ∑ j, (u j)^2) (μ:=μ)).sub
      ((integrable_finsetSum _ it).const_mul 2)
    have ib : Integrable (fun w => 8*(1-2*e)*(c w-e)) μ := (ic.sub (integrable_const e)).const_mul (8*(1-2*e))
    have ig : Integrable (fun w => margin e u (v w) (c w)) μ := ia.add ib
    have r : (∫ w, margin e u (v w) (c w) ∂μ) = margin e u (avg μ v) (∫ w,c w ∂μ) := by
      unfold margin
      rw [integral_add ia ib,integral_sub (integrable_const _) ((integrable_finsetSum _ it).const_mul _),
        integral_const_mul,integral_finsetSum _ it,integral_const_mul,integral_sub ic (integrable_const _)]
      simp [avg,integral_const_mul]
    have hn := integral_nonneg_of_ae (h u)
    have up : (∫ w, margin e u (v w) (c w) ∂μ) ≤ margin e u (avg μ v) e := by
      rw [r]
      unfold margin
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    refine ⟨hn.trans up,fun hz => ?_⟩
    exact (integral_eq_zero_iff_of_nonneg_ae (h u) ig).mp (le_antisymm (up.trans hz.le) hn)
  have sqb := (aux (avg μ v)).1
  simp only [margin,← sq,sub_self,mul_zero,add_zero] at sqb
  obtain ⟨mn,eq⟩ := aux (fun _ => C e)
  simp only [margin,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,sub_self,mul_zero,add_zero] at mn
  have cs := C_sq lo hi
  have pos : 0 < C e := Real.sqrt_pos.mpr (by unfold S; nlinarith)
  push_cast at mn
  refine ⟨by linarith,?_,fun he => eq ?_⟩
  · apply le_of_mul_le_mul_left _ pos
    nlinarith
  · simp [margin,← Finset.mul_sum]
    nlinarith [congrArg (fun x => C e*x) he]

end
end Birrell.Decode
