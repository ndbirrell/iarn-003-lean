module

public import Birrell.SpectralSign
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Extension of the span of three vectors to an ambient rank-three
orthogonal projector. Zero or linearly dependent columns are allowed. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem mask_rank (V : unitary (Matrix ι ι ℂ)) (S : Finset ι) :
    (spectralMat V (fun i => if i ∈ S then 1 else 0)).rank = S.card := by
  classical
  let D := Matrix.diagonal fun i => ((if i ∈ S then 1 else 0 : ℝ) : ℂ)
  let U : Matrix ι ι ℂ := V
  have hv : Uᴴ * U = 1 := V.property.1
  have back : Uᴴ * (U * D * Uᴴ) * U = D := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul,
      Matrix.mul_assoc, hv, Matrix.mul_one]
  have card : D.rank = S.card := by
    rw [show D = Matrix.diagonal fun i => ((if i ∈ S then 1 else 0 : ℝ) : ℂ) from rfl,
      Matrix.rank_diagonal, Fintype.card_subtype]
    congr 1
    ext i
    by_cases h : i ∈ S <;> simp [h]
  change (U * D * Uᴴ).rank = S.card
  rw [← card]
  apply le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  calc
    D.rank = (Uᴴ * (U * D * Uᴴ) * U).rank := congrArg Matrix.rank back.symm
    _ ≤ (U * D * Uᴴ).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- Select a three-dimensional space containing the supplied columns,
filling any missing dimensions from the kernel of B Bᴴ. -/
theorem extend_three (B : Matrix ι (Fin 3) ℂ) (hc : 3 ≤ Fintype.card ι) :
    ∃ P : Matrix ι ι ℂ, P.IsHermitian ∧ P * P = P ∧ P.rank = 3 ∧ P * B = B := by
  classical
  have h := isHermitian_mul_conjTranspose_self B
  let s := Finset.univ.filter fun i => h.eigenvalues i ≠ 0
  have small : s.card ≤ 3 := by
    unfold s
    rw [← Fintype.card_subtype, ← h.rank_eq_card_non_zero_eigs]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width B).trans_eq (Fintype.card_fin 3))
  obtain ⟨S,hs,_,h3⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) small
    (by rwa [Finset.card_univ])
  let d : ι → ℝ := fun i => if i ∈ S then 1 else 0
  let V := h.eigenvectorUnitary
  let P := spectralMat V d
  have idem : P * P = P := by
    rw [show P = spectralMat V d from rfl, spectral_mul]
    apply congrArg (spectralMat V)
    funext i
    by_cases e : i ∈ S <;> simp [d,e]
  have keep : P * (B * Bᴴ) = B * Bᴴ := by
    rw [spectral_rep h, show P = spectralMat V d from rfl, spectral_mul]
    apply congrArg (spectralMat V)
    funext i
    by_cases e : h.eigenvalues i = 0
    · simp [e]
    · have hi := hs (Finset.mem_filter.mpr ⟨Finset.mem_univ i,e⟩)
      simp [d,hi]
  have hz : (P * B - B) * Bᴴ = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, keep, sub_self]
  refine ⟨P, spectral_herm V d, idem, (mask_rank V S).trans h3, ?_⟩
  apply sub_eq_zero.mp
  apply trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [conjTranspose_sub, conjTranspose_mul, Matrix.mul_sub, ← Matrix.mul_assoc, hz,
    Matrix.zero_mul, sub_zero, trace_zero]

end
end Birrell
