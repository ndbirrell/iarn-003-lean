module

public import Birrell.DecodeTheorem

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

variable {A O : Matrix ι ι ℂ}

private theorem second_eq (ha : A.IsHermitian) (ho : BinaryObservable O)
    (he : (O*A).trace.re = traceNorm A) :
    (O*(A*CFC.abs A)).trace.re = (A*A).trace.re := by
  rw [spectral_rep ha,spectral_pairing,spectral_traceNorm] at he
  let V := ha.eigenvectorUnitary
  let d := ha.eigenvalues
  let y := fun i => (((V : Mat)ᴴ * O * (V : Mat)) i i).re
  have h (i) : y i*d i ≤ |d i| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right (ho.bounded V i) (abs_nonneg (d i))
  have sat (i) : y i*d i = |d i| := by
    exact le_antisymm (h i) (sub_nonpos.mp (le_of_eq
      ((Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
        (fun i _ => sub_nonneg.mpr (h i))).mp
          (by rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr he.symm) i (Finset.mem_univ i))))
  rw [spectral_rep ha,spectral_abs,spectral_mul,spectral_mul,spectral_pairing,spectral_trace,
    Complex.ofReal_re]
  refine Finset.sum_congr rfl fun i _ => ?_
  change y i * (d i * |d i|) = d i * d i
  rw [← mul_assoc,sat,← sq,sq_abs,sq]

private theorem contracted (ha : A.IsHermitian) (ho : BinaryObservable O) :
    ((O*O)*(A*A)).trace.re ≤ (A*A).trace.re := by
  have h : BinaryObservable (O*O) := by
    refine ⟨?_,(norm_mul_le _ _).trans ?_⟩
    · exact show (O*O)ᴴ = O*O by rw [conjTranspose_mul,ho.1.eq]
    · simpa using mul_le_mul ho.2 ho.2 (norm_nonneg _) zero_le_one
  rw [spectral_rep ha,spectral_mul,spectral_pairing,spectral_trace,Complex.ofReal_re]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_of_le_one_left (mul_self_nonneg _)
    ((le_abs_self _).trans (h.bounded ha.eigenvectorUnitary i))

/-- Saturation of the variational inequality determines the operator
on the range of the signed matrix, including when the matrix is singular. -/
theorem sign_optimal (ha : A.IsHermitian) (ho : BinaryObservable O) :
    (O*A).trace.re = traceNorm A ↔ O*A = CFC.abs A := by
  refine ⟨fun h => ?_,fun h => by rw [h];rfl⟩
  have absH : (CFC.abs A)ᴴ = CFC.abs A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg A)).isHermitian.eq
  have square : CFC.abs A*CFC.abs A = A*A := by
    rw [spectral_rep ha,spectral_abs,spectral_mul,spectral_mul]
    simp only [← sq,sq_abs]
  have comm : CFC.abs A*A=A*CFC.abs A := by
    rw [spectral_rep ha,spectral_abs,spectral_mul,spectral_mul]
    simp only [mul_comm]
  apply sub_eq_zero.mp
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  obtain ⟨lo,im⟩ := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self
    (O*A-CFC.abs A)).trace_nonneg
  refine Complex.ext (le_antisymm ?_ lo) im.symm
  change ((O*A-CFC.abs A)ᴴ*(O*A-CFC.abs A)).trace.re ≤ 0
  rw [conjTranspose_sub,conjTranspose_mul,ha.eq,ho.1.eq,absH,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_sub,square,trace_sub,trace_sub,trace_sub,
    Matrix.mul_assoc A O,trace_mul_comm A (O*(O*A)),← Matrix.mul_assoc O O,
    Matrix.mul_assoc (O*O),Matrix.mul_assoc A O,trace_mul_comm A (O*CFC.abs A),
    Matrix.mul_assoc O (CFC.abs A),comm, trace_mul_comm (CFC.abs A) (O*A),
    Matrix.mul_assoc O A]
  simp only [Complex.sub_re]
  linarith only [second_eq ha ho h,contracted ha ho]

theorem sign_absolute (ha : A.IsHermitian) (ho : BinaryObservable O) :
    |(O*A).trace.re| = traceNorm A ↔ O*A = CFC.abs A ∨ O*A= -CFC.abs A := by
  have n : BinaryObservable (-O) := ⟨ho.1.neg,by rw [norm_neg]; exact ho.2⟩
  have hn := sign_optimal ha n
  rw [neg_mul,trace_neg,Complex.neg_re,neg_eq_iff_eq_neg,neg_eq_iff_eq_neg] at hn
  rw [← sign_optimal ha ho,← hn]
  have h : 0 ≤ traceNorm A := (Complex.nonneg_iff.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg A)).trace_nonneg).1
  exact abs_eq h

end
end Birrell.Decode.Classify
