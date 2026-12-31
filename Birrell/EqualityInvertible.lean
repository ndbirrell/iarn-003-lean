module

public import Birrell.EqualityEffects

/-! Invertibility of the signed means at a trine strategy. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

private theorem trine_inverse {ρ : Fin 4 → M 3 3} (g : TrineLetters ρ) (j : Fin 3) :
    walsh ρ j * (ρ 0 + (2:ℂ) • ρ j.succ - (2/3:ℂ) • (1 - ρ 0 - ρ j.succ)) = 1 := by
  rw [g.walsh_eq]
  unfold TrineLetters at g
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,
    g.axis.square,(g.rays j).square,g.orthogonal j,g.orthogonal' j,
    smul_zero]
  module

/-- The factor of 1/4 and the possible answer swap preserve invertibility. -/
theorem signed_mean_unit {ρ : Fin 4 → M 3 3} {k : Fin 4}
    (g : TrineLetters (ρ ∘ relabel k)) (j : Fin 3) : IsUnit (walsh (withPrior ρ) j) := by
  have h : IsUnit (walsh (ρ ∘ relabel k) j) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse (trine_inverse g j))
  rw [relabel_walsh] at h
  have hu : IsUnit (walsh ρ j) := by
    split at h
    · simpa using h
    · exact h
  rw [prior_walsh, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
  exact IsUnit.mul (by norm_num) ((Matrix.isUnit_iff_isUnit_det _).mp hu)

end
end Birrell
