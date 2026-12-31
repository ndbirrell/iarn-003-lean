module

public import Birrell.EqualitySupport

/-! The three rank-one projectors of a tight planar frame. The frame
equation forces orthogonality to the axis, gives a complementary frame
and determines every pairwise transition probability. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

structure TrineFrame (Q : M 3 3) (P : Fin 3 → M 3 3) : Prop where
  axis : RayProjector Q
  rays : ∀ j, RayProjector (P j)
  total : frameSum P = (3/2:ℂ) • (1-Q)

namespace TrineFrame
variable {Q : M 3 3} {P : Fin 3 → M 3 3}

theorem orthogonal (h : TrineFrame Q P) (j : Fin 3) : Q * P j = 0 := by
  have sum : Q * frameSum P = 0 := by
    rw [h.total, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, h.axis.square, sub_self,
      smul_zero]
  apply psd_trace_zero h.axis.psd (h.rays j).psd
  have hr := psd_trace_nonneg h.axis.psd (frame_rest_psd h.rays j)
  rw [Matrix.mul_sub, sum, zero_sub, trace_neg, Complex.neg_re] at hr
  exact le_antisymm (neg_nonneg.mp hr) (psd_trace_nonneg h.axis.psd (h.rays j).psd)

theorem orthogonal' (h : TrineFrame Q P) (j : Fin 3) : P j * Q = 0 := by
  have e := congrArg Matrix.conjTranspose (h.orthogonal j)
  rwa [conjTranspose_mul, h.axis.psd.isHermitian.eq, (h.rays j).psd.isHermitian.eq,
    conjTranspose_zero] at e

theorem complement (h : TrineFrame Q P) : TrineFrame Q (fun j => 1 - Q - P j) := by
  refine ⟨h.axis,?_,?_⟩
  · intro j
    apply ray_of_projection
    · exact (Matrix.isHermitian_one.sub h.axis.psd.isHermitian).sub (h.rays j).psd.isHermitian
    · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
        h.axis.square, (h.rays j).square, h.orthogonal j, h.orthogonal' j]
      abel
    · norm_num [trace_sub,trace_one,h.axis.tr,(h.rays j).tr]
  · rw [frameSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← frameSum, h.total]
    module

theorem overlap (h : TrineFrame Q P) {i j : Fin 3} (hij : i ≠ j) :
    (P i * P j).trace = 1/4 := by
  have row (k : Fin 3) :
      (P k * P 0).trace + (P k * P 1).trace + (P k * P 2).trace = 3/2 := by
    rw [← trace_add, ← trace_add, ← Matrix.mul_add, ← Matrix.mul_add, ← Fin.sum_univ_three,
      ← frameSum, h.total, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, h.orthogonal' k,
      sub_zero,trace_smul,(h.rays k).tr,smul_eq_mul,mul_one]
  have a := row 0
  have b := row 1
  have c := row 2
  rw [(h.rays 0).square,(h.rays 0).tr] at a
  rw [(h.rays 1).square,(h.rays 1).tr,trace_mul_comm (P 1) (P 0)] at b
  rw [(h.rays 2).square,(h.rays 2).tr,trace_mul_comm (P 2) (P 0),
    trace_mul_comm (P 2) (P 1)] at c
  have ab : (P 0 * P 1).trace = 1/4 := by linear_combination (a+b-c)/2
  have ac : (P 0 * P 2).trace = 1/4 := by linear_combination (a+c-b)/2
  have bc : (P 1 * P 2).trace = 1/4 := by linear_combination (b+c-a)/2
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | exact ab | exact ac | exact bc |
      rw [trace_mul_comm]; first | exact ab | exact ac | exact bc

end TrineFrame
end
end Birrell
