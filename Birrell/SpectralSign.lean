module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Linarith

/-! The trace-norm variational estimate and its equality witness.
All operator norms in this module use the Euclidean operator norm.
The matrix absolute value is mathlib's positive square root of Aᴴ A. -/

@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

def traceNorm (A : Mat) : ℝ := (CFC.abs A).trace.re

def BinaryObservable (O : Mat) : Prop := O.IsHermitian ∧ ‖O‖ ≤ 1

/-- A single test used in the trace bound, in every orthonormal basis. -/
def BoundedDiagonal (O : Mat) : Prop :=
  ∀ (V : unitary Mat) (i : ι), |(((V : Mat)ᴴ * O * V) i i).re| ≤ 1

theorem BinaryObservable.bounded {O : Mat} (h : BinaryObservable O) :
    BoundedDiagonal O := by
  intro V i
  have v : ‖(V : Mat)ᴴ * O * (V : Mat)‖ = ‖O‖ := by
    rw [CStarRing.norm_mul_coe_unitary]
    exact CStarRing.norm_coe_unitary_mul (star V) O
  exact (Complex.abs_re_le_norm _).trans
    ((Matrix.norm_apply_le_l2_opNorm _ i i).trans (v.le.trans h.2))

theorem reflection_observable {W : Mat} (herm : W.IsHermitian) (sq : W * W = 1) :
    BinaryObservable W := by
  have hs : star W = W := herm.eq
  have mem : W ∈ unitary Mat := ⟨by rw [hs,sq], by rw [hs,sq]⟩
  exact ⟨herm, CStarRing.norm_coe_unitary_le_one ⟨W,mem⟩⟩

/-- Conjugate a real diagonal by an orthonormal change of basis. -/
def spectralMat (V : unitary Mat) (d : ι → ℝ) : Mat :=
  (V : Mat) * Matrix.diagonal (fun i => (d i : ℂ)) * (V : Mat)ᴴ

variable {A O : Matrix ι ι ℂ}

theorem spectral_rep (h : A.IsHermitian) :
    A = spectralMat h.eigenvectorUnitary h.eigenvalues := by
  exact h.spectral_theorem

theorem spectral_diag (h : A.IsHermitian) :
    (h.eigenvectorUnitary : Mat)ᴴ * A * (h.eigenvectorUnitary : Mat) =
      Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) := by
  have e := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at e
  exact e

theorem spectral_herm (V : unitary Mat) (d : ι → ℝ) :
    (spectralMat V d).IsHermitian := by
  have hd : (Matrix.diagonal fun i => (d i : ℂ)).IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    show star (d i : ℂ) = (d i : ℂ)
    simp
  exact Matrix.isHermitian_mul_mul_conjTranspose _ hd

theorem spectral_mul (V : unitary Mat) (s d : ι → ℝ) :
    spectralMat V s * spectralMat V d = spectralMat V (fun i => s i * d i) := by
  have hv : (V : Mat)ᴴ * (V : Mat) = 1 := V.property.1
  unfold spectralMat
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (V : Mat)ᴴ, hv,
    Matrix.mul_one, Matrix.mul_assoc (V : Mat), diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

theorem spectral_trace (V : unitary Mat) (d : ι → ℝ) :
    (spectralMat V d).trace = ↑(∑ i, d i) := by
  have hv : (V : Mat)ᴴ * (V : Mat) = 1 := V.property.1
  rw [spectralMat, trace_mul_comm, ← Matrix.mul_assoc, hv, Matrix.one_mul, trace_diagonal,
    Complex.ofReal_sum]

theorem spectral_refl (V : unitary Mat) {s : ι → ℝ}
    (signs : ∀ i, s i = 1 ∨ s i = -1) :
    spectralMat V s * spectralMat V s = 1 := by
  have hs : (fun i => s i * s i) = (fun _ => (1:ℝ)) := by
    funext i
    rcases signs i with e|e <;> simp [e]
  have hv : (V : Mat) * (V : Mat)ᴴ = 1 := V.property.2
  rw [spectral_mul, hs, spectralMat]
  simp only [Complex.ofReal_one, diagonal_one, Matrix.mul_one, hv]

theorem spectral_abs (V : unitary Mat) (d : ι → ℝ) :
    CFC.abs (spectralMat V d) = spectralMat V (fun i => |d i|) := by
  have hd : (Matrix.diagonal fun i => (↑|d i| : ℂ)).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    exact fun i => Complex.zero_le_real.mpr (abs_nonneg _)
  have pos : 0 ≤ spectralMat V (fun i => |d i|) :=
    (hd.mul_mul_conjTranspose_same (V : Mat)).nonneg
  have herm : star (spectralMat V d) = spectralMat V d := (spectral_herm V d).eq
  rw [CFC.abs, CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) pos, herm,
    spectral_mul, spectral_mul]
  simp only [← sq, sq_abs]

theorem spectral_traceNorm (V : unitary Mat) (d : ι → ℝ) :
    traceNorm (spectralMat V d) = ∑ i, |d i| := by
  rw [traceNorm, spectral_abs, spectral_trace, Complex.ofReal_re]

theorem spectral_pairing (V : unitary Mat) (d : ι → ℝ) (B : Mat) :
    (B * spectralMat V d).trace.re =
      ∑ i, (((V : Mat)ᴴ * B * (V : Mat)) i i).re * d i := by
  unfold spectralMat
  rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp [Matrix.trace, Complex.re_sum, Complex.mul_re]

/-- Holds in every finite dimension. Only the real diagonal entries are
needed, so both a norm bound and two PSD effects can feed the same proof. -/
theorem trace_le_traceNorm (h : A.IsHermitian) (ho : BoundedDiagonal O) :
    Complex.re (Matrix.trace (O * A)) ≤ traceNorm A := by
  rw [spectral_rep h, spectral_pairing, spectral_traceNorm]
  refine Finset.sum_le_sum (fun i _ => ?_)
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right (ho h.eigenvectorUnitary i) (abs_nonneg (h.eigenvalues i)))

/-- Matching signs attain the absolute value as a matrix identity. -/
theorem sign_product (V : unitary Mat) {s d : ι → ℝ}
    (matchSign : ∀ i, s i * d i = |d i|) :
    spectralMat V s * spectralMat V d = CFC.abs (spectralMat V d) := by
  rw [spectral_mul, spectral_abs, funext matchSign]

end
end Birrell
