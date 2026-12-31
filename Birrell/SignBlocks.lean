module

public import Birrell.Game

/-! Two-column factors for the Walsh means and the 3+1 form of balanced reflections. -/

@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix

/-- Every triple of balanced Hermitian reflections has the required readout blocks. -/
theorem pack_reflections (W : Fin 3 → Op) (hh : ∀ j, (W j).IsHermitian)
    (ht : ∀ j, (W j).trace = 0) (hs : ∀ j, W j * W j = 1) :
    ∃ R : Readout, R.obs = W := by
  let F : Fin 3 → M 3 3 := fun j => (W j).submatrix Sum.inl Sum.inl
  let K : Fin 3 → M 3 1 := fun j => (W j).submatrix Sum.inl Sum.inr
  let g : Fin 3 → ℝ := fun j => (W j (.inr 0) (.inr 0)).re
  have blocks (j : Fin 3) : reflectionBlock (F j) (K j) (g j) = W j := by
    ext (a | a) (c | c) : 2
    · rfl
    · rfl
    · exact (hh j).apply (.inr a) (.inl c)
    · rw [Subsingleton.elim a 0, Subsingleton.elim c 0, reflectionBlock,
        fromBlocks_apply₂₂, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
      exact Complex.conj_eq_iff_re.mp ((hh j).apply (.inr 0) (.inr 0))
  refine ⟨⟨F, K, g, fun j => (hh j).submatrix Sum.inl, ?_, ?_⟩, funext blocks⟩
  · intro j
    rw [blocks, ht]
  · intro j
    rw [blocks, hs]

/-- The positive and negative Walsh signs each select exactly two columns. -/
theorem walsh_factor (U : M 3 4) (b : M 1 4) (j : Fin 3) :
    ∃ X Y : Matrix Ix (Fin 2) ℂ, walsh (prep U b) j = X * Xᴴ - Y * Yᴴ := by
  let pair (i k : Fin 4) : Matrix Ix (Fin 2) ℂ :=
    of fun a => ![ket U b i a 0, ket U b k a 0]
  have gram (i k : Fin 4) :
      pair i k * (pair i k)ᴴ = prep U b i + prep U b k := by
    ext a c : 2
    simp [pair, prep, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases j
  · exact ⟨pair 0 1, pair 2 3, by rw [gram, gram]; rfl⟩
  · refine ⟨pair 0 2, pair 1 3, ?_⟩
    simp [walsh, gram]
    abel
  · refine ⟨pair 0 3, pair 1 2, ?_⟩
    simp [walsh, gram]
    abel

end Birrell
