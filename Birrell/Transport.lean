module

public import Birrell.Gram

/-! Identification of the discarded right singular projector in B4. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

def gram (U : M 3 4) (b : M 1 4) : M 4 4 := Uᴴ * U + bᴴ * b
def discardedRight (b : M 1 4) : M 4 4 := (cost b : ℂ)⁻¹ • (bᴴ * b)

theorem transported {U : M 3 4} {b : M 1 4}
    (cross : U * bᴴ = 0) (pos : 0 < cost b) :
    let P := discardedRight b
    P.IsHermitian ∧ P*P = P ∧ P.trace = 1 ∧
    gram U b * P = (cost b : ℂ) • P ∧
    (∀ i, pop b i = 4*cost b*(P i i).re) ∧
    rightResidual U b = gram U b - (cost b : ℂ) • P -
      ((1-(cost b : ℂ))/3) • ((1 : M 4 4)-P) := by
  have nz : (cost b : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have bb : (bᴴ * b)*(bᴴ * b) = (cost b : ℂ) • (bᴴ * b) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, discarded, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
  have ub : Uᴴ * U * (bᴴ * b) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, cross, Matrix.zero_mul, Matrix.mul_zero]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (discardedRight b)ᴴ = _
    simp [discardedRight]
  · rw [discardedRight, Matrix.smul_mul, Matrix.mul_smul, bb, inv_smul_smul₀ nz]
  · rw [discardedRight, trace_smul, trace_mul_comm, discarded, trace_smul, trace_one]
    simp [nz]
  · rw [gram,discardedRight,Matrix.mul_smul, Matrix.add_mul, ub, zero_add, bb,
       inv_smul_smul₀ nz, smul_inv_smul₀ nz]
  · intro i
    rw [discardedRight, Matrix.smul_apply, smul_eq_mul, gram_diag, Fin.sum_univ_one,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, pop]
    field_simp
  · unfold rightResidual scaledResidual gram discardedRight
    dsimp only
    rw [smul_inv_smul₀ nz, add_sub_cancel_right, smul_sub, smul_add, inv_smul_smul₀ nz,
      mul_smul, inv_smul_smul₀ nz, smul_comm]
    module

theorem B4_diagonal_complex {U : M 3 4} {b : M 1 4} (h : UnitColumns U b)
    (cross : U * bᴴ = 0) (pos : 0 < cost b) (i : Fin 4) :
    rightResidual U b i i =
      (↑((1-4*cost b)*(pop b i-cost b)/(12*cost b)) : ℂ) := by
  have he : (rightResidual U b)ᴴ = rightResidual U b := by
    simp [rightResidual,scaledResidual]
  have hh := congrArg (fun z : ℂ => z.im)
    (show star (rightResidual U b i i) = rightResidual U b i i by
      rw [← conjTranspose_apply, he])
  simp at hh
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact (B4_positive h cross pos).1 i
  · rw [Complex.ofReal_im]
    linarith

end
end Birrell
