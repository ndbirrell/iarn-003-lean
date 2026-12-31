module

public import Birrell.Game
public import Birrell.SpectralSign

/-! Choose a right spectral basis for the four preparation columns.
One least eigenvalue is assigned to the one-dimensional summand of Ix.
The Gram matrix can be singular and its least eigenvalue can be repeated. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

theorem gram_frame {ι : Type} [Fintype ι] (A : Matrix ι (Fin 4) ℂ) :
    ∃ (V : Matrix (Fin 4) Ix ℂ) (d : Ix → ℝ),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      (A * V)ᴴ * (A * V) = Matrix.diagonal (fun i => (d i : ℂ)) ∧
      (∀ i, 0 ≤ d i) ∧ (∀ i, d (.inr 0) ≤ d i) := by
  have hp := posSemidef_conjTranspose_mul_self A
  let h := hp.isHermitian
  let W : M 4 4 := h.eigenvectorUnitary
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ h.eigenvalues Finset.univ_nonempty
  let f : Ix ≃ Fin 4 := Fintype.equivOfCardEq (by simp [Ix])
  let e := f.trans (Equiv.swap (f (.inr 0)) k)
  have ek : e (.inr 0) = k := Equiv.swap_apply_left _ _
  refine ⟨W.submatrix id e, fun i => h.eigenvalues (e i), ?_, ?_, ?_,
    fun i => hp.eigenvalues_nonneg (e i), ?_⟩
  · have idW : Wᴴ * W = 1 := h.eigenvectorUnitary.property.1
    rw [conjTranspose_submatrix, ← submatrix_mul Wᴴ W e id e Function.bijective_id,
      idW, submatrix_one_equiv]
  · have Wid : W * Wᴴ = 1 := h.eigenvectorUnitary.property.2
    rw [conjTranspose_submatrix, submatrix_mul_equiv, Wid]
    rfl
  · have g : (A * W)ᴴ * (A * W) =
        Matrix.diagonal fun i => (h.eigenvalues i : ℂ) := by
      rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Wᴴ Aᴴ]
      exact spectral_diag h
    have sub : A * W.submatrix id e = (A * W).submatrix id e :=
      (submatrix_mul A W id id e Function.bijective_id).symm
    rw [sub, conjTranspose_submatrix,
      ← submatrix_mul (A * W)ᴴ (A * W) e id e Function.bijective_id,
      g, submatrix_diagonal_equiv]
    rfl
  · intro i
    change h.eigenvalues (e (.inr 0)) ≤ h.eigenvalues (e i)
    rw [ek]
    exact hk _ (Finset.mem_univ (e i))

end
end Birrell
