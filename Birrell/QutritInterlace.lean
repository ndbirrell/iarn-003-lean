module

public import Birrell.Paper2Statement

/-! The middle eigenvalue bound for a rank-one subtraction in Theorem 3. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

/-- If both of the last two eigenvalues fell below the lower bound on A,
the subtracted matrix would have rank at least two. -/
theorem qutrit_interlace {A : M 3 3} {w : ℝ}
    (ha : (A - (w : ℂ) • (1 : M 3 3)).PosSemidef) (v : M 3 1)
    (V : unitary (M 3 3)) (d : Fin 3 → ℝ)
    (he : A - (2:ℂ) • (v * vᴴ) = spectralMat V d) (hs : d 2 ≤ d 1) :
    w ≤ d 1 := by
  by_contra! hw
  let W : M 3 3 := V
  let D := Matrix.diagonal (fun i => (d i : ℂ))
  let e : Fin 2 → Fin 3 := Fin.succ
  have hu : Wᴴ * W = 1 := V.property.1
  have hspec : Wᴴ * spectralMat V d * W = D := by
    change Wᴴ * (W * D * Wᴴ) * W = D
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul,
      Matrix.mul_assoc, hu, Matrix.mul_one]
  have hdiag : (((w : ℂ) • (1 : M 3 3) - D).submatrix e e).PosDef := by
    have eq : (w : ℂ) • (1 : M 3 3) - D =
        Matrix.diagonal (fun i => ((w - d i : ℝ) : ℂ)) := by
      ext i j : 2
      by_cases h : i = j <;> simp [D, h]
    rw [eq, submatrix_diagonal _ e (Fin.succ_injective 2)]
    apply PosDef.diagonal
    intro i
    apply Complex.zero_lt_real.mpr
    fin_cases i
    · exact sub_pos.mpr hw
    · exact sub_pos.mpr (hs.trans_lt hw)
  let B := Wᴴ * ((2:ℂ) • (v * vᴴ)) * W
  have eq : B = ((w : ℂ) • (1 : M 3 3) - D) +
      Wᴴ * (A - (w : ℂ) • (1 : M 3 3)) * W := by
    have ev : (2:ℂ) • (v * vᴴ) = A - spectralMat V d := by rw [← he, sub_sub_cancel]
    unfold B
    rw [ev, Matrix.mul_sub, Matrix.sub_mul, hspec, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hu]
    abel
  have hp : (B.submatrix e e).PosDef := by
    rw [eq]
    exact hdiag.add_posSemidef ((ha.conjTranspose_mul_mul_same W).submatrix e)
  have small : B.rank ≤ 1 := by
    unfold B
    rw [← Matrix.smul_mul]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
      ((rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin 1))))
  have impossible : Fintype.card (Fin 2) ≤ 1 := by
    rw [← rank_of_isUnit _ hp.isUnit]
    exact (rank_submatrix_le B e e).trans small
  exact (by decide : ¬ Fintype.card (Fin 2) ≤ 1) impossible

end
end Birrell
