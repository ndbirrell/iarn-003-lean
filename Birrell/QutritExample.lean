module

public import Birrell.Paper2Statement

/-! Sharpness of the qutrit decoding bound with rational entries.
Q projects onto the all-ones direction. For question j, F j projects
onto the difference of the two basis vectors indexed by the other two
coordinates. The three remaining letters lie in the plane orthogonal to Q. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder
noncomputable section

namespace Trine
private def Q : M 3 3 := of fun _ _ => 1/3
private def F (j : Fin 3) : M 3 3 := of fun a b =>
  if a = j ∨ b = j then 0 else if a = b then 1/2 else -(1/2)

private theorem q_herm : Q.IsHermitian := by
  ext a b : 2
  simp [Q]

private theorem q_sq : Q * Q = Q := by
  ext a b : 2
  norm_num [Q, Matrix.mul_apply, Fin.sum_univ_three]

private theorem q_trace : Q.trace = 1 := by
  norm_num [Q, Matrix.trace, Fin.sum_univ_three]

private theorem f_herm (j : Fin 3) : (F j).IsHermitian := by
  ext a b : 2
  simp [F, or_comm, eq_comm]

private theorem f_sq (j : Fin 3) : F j * F j = F j := by
  ext a b : 2
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [F, Matrix.mul_apply, Fin.sum_univ_three]

private theorem f_trace (j : Fin 3) : (F j).trace = 1 := by
  fin_cases j <;> norm_num [F, Matrix.trace, Fin.sum_univ_three]

private theorem f_q (j : Fin 3) : F j * Q = 0 := by
  ext a b : 2
  fin_cases j <;> fin_cases a <;> norm_num [F, Q, Matrix.mul_apply, Fin.sum_univ_three]

private theorem q_f (j : Fin 3) : Q * F j = 0 := by
  have e := congrArg Matrix.conjTranspose (f_q j)
  rwa [conjTranspose_mul, q_herm.eq, (f_herm j).eq, conjTranspose_zero] at e

private theorem overlap (j k : Fin 3) (h : j ≠ k) : (F j * F k).trace = 1/4 := by
  fin_cases j <;> fin_cases k <;>
    first | exact (h rfl).elim | norm_num [F, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]

private theorem psd {A : M 3 3} (ha : A.IsHermitian) (hs : A*A = A) : A.PosSemidef := by
  have e := posSemidef_conjTranspose_mul_self A
  rwa [ha.eq, hs] at e

private theorem compl_psd {A : M 3 3} (ha : A.IsHermitian) (hs : A*A = A) :
    (1-A).PosSemidef := by
  apply psd (Matrix.isHermitian_one.sub ha)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hs, sub_self, sub_zero]

private def E (j : Fin 3) := 1 - F j
private def R (j : Fin 3) := 1 - (Q + F j)

private theorem effects (j : Fin 3) : BinaryEffects (E j) (F j) :=
  ⟨compl_psd (f_herm j) (f_sq j), psd (f_herm j) (f_sq j), sub_add_cancel _ _⟩

private theorem state (j : Fin 3) : Density (R j) := by
  refine ⟨compl_psd (q_herm.add (f_herm j)) ?_,?_⟩
  · rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, q_sq, f_sq, q_f, f_q, add_zero, zero_add]
  · norm_num [R, trace_sub, trace_add, trace_one, q_trace, f_trace]

private theorem first (j : Fin 3) : (E j * Q).trace = 1 := by
  rw [E, Matrix.sub_mul, Matrix.one_mul, f_q, sub_zero, q_trace]

private theorem paired (j : Fin 3) : (E j * R j).trace = 1 := by
  have z : F j * R j = 0 := by
    rw [R, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, f_q, f_sq, zero_add, sub_self]
  rw [E, Matrix.sub_mul, Matrix.one_mul, z, sub_zero, (state j).2]

private theorem other (j k : Fin 3) (h : j ≠ k) : (F j * R k).trace = 3/4 := by
  rw [R, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, f_q, zero_add, trace_sub,
    f_trace, overlap j k h]
  norm_num

end Trine
open Trine

/-- A strategy attaining 7/8 with zero exclusion loss. The extra
measurement has support on just the first two output labels. -/
theorem qutrit_attainment :
    ∃ (ρ : Fin 4 → M 3 3) (E F : Fin 3 → M 3 3) (D : Fin 4 → M 3 3),
      (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧
      paperSuccess ρ E F = 7/8 ∧ (∀ i, (D i).PosSemidef) ∧
      (∑ i, D i) = 1 ∧ D 2 = 0 ∧ D 3 = 0 ∧ (∑ i, (D i * ρ i).trace) = 0 := by
  let ρ : Fin 4 → M 3 3 := ![Trine.Q, R 0, R 1, R 2]
  let D : Fin 4 → M 3 3 := ![1 - Trine.Q, Trine.Q, 0, 0]
  refine ⟨ρ,E,F,D,?_,effects,?_,?_,?_,rfl,rfl,?_⟩
  · intro i
    fin_cases i
    · exact ⟨psd q_herm q_sq,q_trace⟩
    · exact state 0
    · exact state 1
    · exact state 2
  · have sum (j : Fin 3) : ∑ i, (correctEffect E F j i * ρ i).trace.re = 7/2 := by
      fin_cases j <;>
        norm_num [ρ, Fin.sum_univ_succ, correctEffect, first, paired, other]
    norm_num [paperSuccess, sum]
  · intro i
    fin_cases i
    · exact compl_psd q_herm q_sq
    · exact psd q_herm q_sq
    · exact PosSemidef.zero
    · exact PosSemidef.zero
  · simp [D, Fin.sum_univ_succ]
  · have z : (1 - Trine.Q) * Trine.Q = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, q_sq, sub_self]
    have p : Trine.Q * R 0 = 0 := by
      rw [R, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, q_sq, q_f, add_zero, sub_self]
    simp [D, ρ, Fin.sum_univ_succ, z, p]

end
end Birrell
