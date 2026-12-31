module

public import Birrell.SpectralSign

/-! A rectangular polar factor for a matrix whose columns are orthogonal.
The inverse diagonal is zero on zero entries. The Gram kernel identity
makes this construction valid even when some columns vanish. -/

@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- Normalising the nonzero columns of Y gives a contraction T.
Its initial projection acts as the identity on the range of the
diagonal matrix of column lengths. -/
theorem column_polar {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Y : Matrix ι κ ℂ) (d : κ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hy : Yᴴ * Y = Matrix.diagonal (fun i => (d i : ℂ))) :
    ∃ T : Matrix ι κ ℂ, ‖T‖ ≤ 1 ∧
      T * Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) = Y ∧
      Tᴴ * T * Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) =
        Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) := by
  let s : κ → ℂ := fun i => Real.sqrt (d i)
  let D := Matrix.diagonal s
  let R := Matrix.diagonal fun i => (s i)⁻¹
  let T := Y * R
  have gram : Yᴴ * Y = D * D := by
    unfold D
    rw [hy, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [s, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hd i)]
  have herm : Rᴴ = R := by
    unfold R
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp [s]
  have drd : D * R * D = D := by
    unfold D R
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : s i = 0 <;> simp [h]
  have comm : D * R = R * D := by
    unfold D R
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)
  have proj : Tᴴ * T = D * R := by
    unfold T
    rw [conjTranspose_mul, herm, ← Matrix.mul_assoc, Matrix.mul_assoc R Yᴴ Y, gram,
      ← Matrix.mul_assoc R D D, ← comm, drd]
  refine ⟨T, ?_, ?_, ?_⟩
  · have n : ‖T‖ * ‖T‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, proj]
      unfold R D
      rw [Matrix.diagonal_mul_diagonal, Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      by_cases h : s i = 0 <;> simp [h]
    nlinarith
  · have z : Y * (R * D - 1) = 0 := by
      apply (Matrix.conjTranspose_mul_self_mul_eq_zero Y _).mp
      rw [gram, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc D R D,
        drd, sub_self]
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, ← Matrix.mul_assoc] at z
    exact z
  · rw [proj]
    exact drd

end
end Birrell
