module

public import Birrell.Base

/-!
# Appendix B. Block identities for a single question

The first summand is the range of the rank-three projector. The second
summand has dimension one. The hypotheses on the reflection are imposed
on the whole block matrix.
-/

@[expose] public section
set_option autoImplicit false
open Matrix ComplexConjugate

namespace Birrell
noncomputable section

def reflectionBlock (F : M 3 3) (K : M 3 1) (g : ℝ) :=
  fromBlocks F K Kᴴ ((g : ℂ) • (1 : M 1 1))

def signedBlock (A : M 3 3) (X : M 3 1) :=
  fromBlocks A X Xᴴ ((-A.trace) • (1 : M 1 1))

variable {F A : M 3 3} {K X : M 3 1} {g : ℝ}

theorem reflection_trace (ht : (reflectionBlock F K g).trace = 0) :
    F.trace = -(g : ℂ) := by
  apply eq_neg_of_add_eq_zero_left
  simpa [reflectionBlock, trace_fromBlocks, trace_smul, trace_one] using ht

/-- Subtracting the scalar part in both factors costs a single trace product.
Only the first factor needs to be Hermitian. -/
private theorem hs_center_block (hF : F.IsHermitian) (hf : F.trace = -(g : ℂ)) :
    hs (center F) (center A) = (F * A).trace.re + g / 3 * A.trace.re := by
  have hc : ((center F)ᴴ * center A).trace =
      (F * A).trace + ((g / 3 : ℝ) : ℂ) * A.trace := by
    unfold center
    rw [conjTranspose_sub, hF.eq, conjTranspose_smul, conjTranspose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one]
    simp only [trace_sub, trace_smul, smul_eq_mul, trace_one, Fintype.card_fin,
      hf, Complex.star_def]
    norm_num
    ring
  unfold hs
  rw [hc]
  simp [Complex.mul_re]

/-- The two diagonal equations of the involution determine both norms. -/
theorem block_norms (hF : F.IsHermitian) (ht : (reflectionBlock F K g).trace = 0)
    (hu : reflectionBlock F K g * reflectionBlock F K g = 1) :
    sqF K = 1 - g ^ 2 ∧ sqF (center F) = 2 + 2 / 3 * g ^ 2 := by
  have hf := reflection_trace ht
  unfold reflectionBlock at hu
  rw [fromBlocks_multiply] at hu
  have hd := fromBlocks_inj.mp (hu.trans fromBlocks_one.symm)
  have h₁ := congrArg Matrix.trace hd.1
  have h₂ := congrArg Matrix.trace hd.2.2.2
  rw [trace_add, trace_mul_comm K Kᴴ, trace_one, Fintype.card_fin] at h₁
  rw [trace_add, Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul, trace_one, Fintype.card_fin] at h₂
  have k : sqF K = 1 - g ^ 2 := by
    have hr := congrArg Complex.re h₂
    norm_num [Complex.mul_re] at hr
    unfold sqF hs
    linarith
  refine ⟨k, ?_⟩
  have hr := congrArg Complex.re h₁
  norm_num at hr
  rw [sqF, hs_center_block hF hf, hf, Complex.neg_re, Complex.ofReal_re]
  unfold sqF hs at k
  linarith

/-- The trace decomposition in Appendix B, before averaging over questions. -/
theorem block_trace (hF : F.IsHermitian) (ht : (reflectionBlock F K g).trace = 0) :
    (reflectionBlock F K g * signedBlock A X).trace.re =
      -4 / 3 * g * A.trace.re + hs (center F) (center A) + 2 * hs K X := by
  have cross : (K * Xᴴ).trace.re = (Kᴴ * X).trace.re := by
    rw [trace_mul_comm, ← Complex.conj_re (Kᴴ * X).trace, ← Complex.star_def,
      ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [hs_center_block hF (reflection_trace ht), reflectionBlock, signedBlock,
    fromBlocks_multiply, trace_fromBlocks, trace_add, trace_add, Matrix.smul_mul,
    Matrix.one_mul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
    trace_one, Fintype.card_fin]
  norm_num [hs, Complex.mul_re, cross]
  ring

end
end Birrell
