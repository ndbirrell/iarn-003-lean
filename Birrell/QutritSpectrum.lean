module

public import Birrell.Paper2Statement

/-! An ordered spectral basis for each three-dimensional operator.
The first and last entries provide the two Rayleigh bounds. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section

structure QSpec (A : M 3 3) where
  V : unitary (M 3 3)
  d : Fin 3 → ℝ
  order : Antitone d
  rep : A = spectralMat V d

theorem ordered_qspec {A : M 3 3} (h : A.IsHermitian) : Nonempty (QSpec A) := by
  let e : Fin 3 ≃ Fin 3 := Fintype.equivOfCardEq (Fintype.card_fin _)
  let U : M 3 3 := h.eigenvectorUnitary
  let W := U.submatrix id e
  have left : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have right : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have wl : Wᴴ * W = 1 := by
    rw [show W = U.submatrix id e from rfl, conjTranspose_submatrix,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, left, submatrix_one_equiv]
  have wr : W * Wᴴ = 1 := by
    rw [show W = U.submatrix id e from rfl, conjTranspose_submatrix, submatrix_mul_equiv, right]
    rfl
  let V : unitary (M 3 3) := ⟨W,wl,wr⟩
  let d : Fin 3 → ℝ := h.eigenvalues₀
  have diag : Wᴴ * A * W = Matrix.diagonal fun i => (d i : ℂ) := by
    have b : Wᴴ * A = (Uᴴ * A).submatrix e id := by
      rw [show W = U.submatrix id e from rfl, conjTranspose_submatrix]
      exact (submatrix_mul Uᴴ A e id id Function.bijective_id).symm
    rw [b, show W = U.submatrix id e from rfl,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      show Uᴴ * A * U = _ from spectral_diag h, submatrix_diagonal_equiv]
    apply congrArg Matrix.diagonal
    funext i
    change (d (e.symm (e i)) : ℂ) = (d i : ℂ)
    rw [e.symm_apply_apply]
  refine ⟨⟨V,d,h.eigenvalues₀_antitone,?_⟩⟩
  change A = W * Matrix.diagonal (fun i => (d i : ℂ)) * Wᴴ
  rw [← diag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, wr, Matrix.one_mul,
    Matrix.mul_assoc, wr, Matrix.mul_one]

namespace QSpec
variable {A : M 3 3} (s : QSpec A)

theorem trace_eq : A.trace.re = s.d 0 + s.d 1 + s.d 2 := by
  simp only [s.rep, spectral_trace, Complex.ofReal_re, Fin.sum_univ_three]

theorem square_eq : (A*A).trace.re = s.d 0 ^ 2 + s.d 1 ^ 2 + s.d 2 ^ 2 := by
  simp only [s.rep, spectral_mul, spectral_trace, Complex.ofReal_re, Fin.sum_univ_three]
  simp only [sq]

theorem lower : (A - (s.d 2 : ℂ) • (1 : M 3 3)).PosSemidef := by
  let W : M 3 3 := s.V
  have hw : W * Wᴴ = 1 := s.V.property.2
  have hp : (Matrix.diagonal fun i => ((s.d i - s.d 2 : ℝ) : ℂ)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr
      (sub_nonneg.mpr (s.order (by omega : i ≤ 2)))
  have hd : Matrix.diagonal (fun i => ((s.d i - s.d 2 : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => (s.d i : ℂ)) - (s.d 2 : ℂ) • (1 : M 3 3) := by
    ext i j : 2
    by_cases h : i = j <;> simp [h]
  rw [hd] at hp
  have q := hp.mul_mul_conjTranspose_same W
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hw] at q
  simp only [s.rep]
  exact q

theorem upper : ((s.d 0 : ℂ) • (1 : M 3 3) - A).PosSemidef := by
  let W : M 3 3 := s.V
  have hw : W * Wᴴ = 1 := s.V.property.2
  have hp : (Matrix.diagonal fun i => ((s.d 0 - s.d i : ℝ) : ℂ)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr
      (sub_nonneg.mpr (s.order (by omega : 0 ≤ i)))
  have hd : Matrix.diagonal (fun i => ((s.d 0 - s.d i : ℝ) : ℂ)) =
      (s.d 0 : ℂ) • (1 : M 3 3) - Matrix.diagonal (fun i => (s.d i : ℂ)) := by
    ext i j : 2
    by_cases h : i = j <;> simp [h]
  rw [hd] at hp
  have q := hp.mul_mul_conjTranspose_same W
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hw] at q
  simp only [s.rep]
  exact q

theorem direction (i : Fin 3) :
    ∃ y : M 3 1, yᴴ * y = 1 ∧ A * y = (s.d i : ℂ) • y := by
  let W : M 3 3 := s.V
  let y : M 3 1 := W.submatrix id (fun _ => i)
  have h : Wᴴ * W = 1 := s.V.property.1
  have e : A * W = W * Matrix.diagonal (fun j => (s.d j : ℂ)) := by
    simp only [s.rep, spectralMat]
    change W * _ * Wᴴ * W = _
    rw [Matrix.mul_assoc, h, Matrix.mul_one]
  refine ⟨y,?_,?_⟩
  · rw [show y = W.submatrix id (fun _ : Fin 1 => i) from rfl, conjTranspose_submatrix,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, h]
    ext a b : 2
    rw [Subsingleton.elim a b]
    simp
  · ext a b : 2
    change (A * W) a i = (s.d i : ℂ) * W a i
    rw [e, Matrix.mul_diagonal, mul_comm]

theorem nonneg (ha : A.PosSemidef) (i : Fin 3) : 0 ≤ s.d i := by
  obtain ⟨y,unit,ev⟩ := s.direction i
  have q := ha.conjTranspose_mul_mul_same y
  rw [Matrix.mul_assoc, ev, Matrix.mul_smul, unit] at q
  have z : 0 ≤ ((s.d i : ℂ) • (1 : M 1 1)) 0 0 := q.diag_nonneg
  simpa using (Complex.nonneg_iff.mp z).1

end QSpec
end
end Birrell
