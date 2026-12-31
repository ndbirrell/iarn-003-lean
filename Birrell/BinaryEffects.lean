module

public import Birrell.SpectralSign

/-! Binary POVMs and the projective measurement associated to a reflection. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable {E F W : Matrix ι ι ℂ}

def BinaryEffects (E F : Mat) : Prop :=
  E.PosSemidef ∧ F.PosSemidef ∧ E + F = 1

theorem BinaryEffects.bounded (h : BinaryEffects E F) : BoundedDiagonal (E-F) := by
  intro V i
  have hp : 0 ≤ ((V : Mat)ᴴ * E * (V : Mat)) i i :=
    (h.1.conjTranspose_mul_mul_same (V : Mat)).diag_nonneg
  have hn : 0 ≤ ((V : Mat)ᴴ * F * (V : Mat)) i i :=
    (h.2.1.conjTranspose_mul_mul_same (V : Mat)).diag_nonneg
  have e : (V : Mat)ᴴ * E * (V : Mat) + (V : Mat)ᴴ * F * (V : Mat) = 1 := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, h.2.2, Matrix.mul_one]
    exact V.property.1
  have f := congrArg (fun A : Mat => (A i i).re) e
  simp only [Matrix.add_apply, Complex.add_re, Matrix.one_apply_eq, Complex.one_re] at f
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Complex.sub_re, abs_le]
  constructor <;> linarith [(Complex.nonneg_iff.mp hp).1,(Complex.nonneg_iff.mp hn).1]

theorem observable_of_bounded (hh : W.IsHermitian) (hb : BoundedDiagonal W) :
    BinaryObservable W := by
  refine ⟨hh,?_⟩
  have h := hb hh.eigenvectorUnitary
  simp only [spectral_diag hh, Matrix.diagonal_apply_eq, Complex.ofReal_re] at h
  let V := hh.eigenvectorUnitary
  have hv : ‖(V : Mat)ᴴ * W * (V : Mat)‖ = ‖W‖ := by
    rw [CStarRing.norm_mul_coe_unitary]
    exact CStarRing.norm_coe_unitary_mul (star V) W
  rw [← hv, spectral_diag hh, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by simpa using h i)

theorem BinaryEffects.observable (h : BinaryEffects E F) : BinaryObservable (E-F) :=
  observable_of_bounded (h.1.isHermitian.sub h.2.1.isHermitian) h.bounded

/-- The outcome with eigenvalue +1. The other outcome is plusEffect (-W). -/
def plusEffect (W : Mat) : Mat := (2 : ℂ)⁻¹ • (1 + W)

theorem plusEffect_projector (hh : W.IsHermitian) (hs : W * W = 1) :
    (plusEffect W).IsHermitian ∧ plusEffect W * plusEffect W = plusEffect W := by
  constructor
  · show (plusEffect W)ᴴ = plusEffect W
    simp [plusEffect, hh.eq]
  · unfold plusEffect
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul _ _ W,
      Matrix.mul_one, Matrix.one_mul, hs, add_comm W, ← two_smul ℂ (1 + W),
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem reflection_effects (hh : W.IsHermitian) (hs : W * W = 1) :
    BinaryEffects (plusEffect W) (plusEffect (-W)) ∧
      plusEffect W - plusEffect (-W) = W := by
  have pos {A : Mat} (ha : A.IsHermitian) (h2 : A * A = 1) :
      (plusEffect A).PosSemidef := by
    obtain ⟨herm,sq⟩ := plusEffect_projector ha h2
    have p := posSemidef_conjTranspose_mul_self (plusEffect A)
    rwa [herm.eq,sq] at p
  refine ⟨⟨pos hh hs, pos hh.neg (by rw [neg_mul, mul_neg, neg_neg, hs]),?_⟩,?_⟩
  · unfold plusEffect
    rw [← smul_add, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ (1 : Mat),
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  · unfold plusEffect
    rw [← smul_sub, add_sub_add_left_eq_sub, sub_neg_eq_add, ← two_smul ℂ W,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

end
end Birrell
