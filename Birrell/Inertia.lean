module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

set_option autoImplicit false

namespace Birrell

open Matrix
open scoped ComplexOrder

/-- On the strictly positive coordinates, the first Gram matrix is positive
definite. Its rank is bounded by the number of columns of its factor. -/
private theorem positive_count_le_two {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (X Y : Matrix ι (Fin 2) ℂ)
    (h : diagonal (fun i => (d i : ℂ)) = X * Xᴴ - Y * Yᴴ) :
    (Finset.univ.filter fun i => 0 < d i).card ≤ 2 := by
  let s := Finset.univ.filter fun i => 0 < d i
  let e : s → ι := Subtype.val
  let A := X.submatrix e id
  let B := Y.submatrix e id
  have hD : ((diagonal (fun i => (d i : ℂ))).submatrix e e).PosDef := by
    rw [submatrix_diagonal _ e Subtype.val_injective]
    exact PosDef.diagonal fun i => Complex.zero_lt_real.mpr (Finset.mem_filter.mp i.property).2
  have hA : (A * Aᴴ).PosDef := by
    change ((X * Xᴴ).submatrix e e).PosDef
    rw [← eq_sub_iff_add_eq.mp h]
    exact hD.add_posSemidef (posSemidef_self_mul_conjTranspose B)
  calc
    s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ = (A * Aᴴ).rank := (rank_of_isUnit _ hA.isUnit).symm
    _ ≤ A.rank := rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin 2) := rank_le_card_width A
    _ = 2 := Fintype.card_fin 2

/-- A diagonal difference of two Gram matrices with two columns per factor
has at most two strictly positive and at most two strictly negative entries. -/
theorem diagonal_inertia {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (X Y : Matrix ι (Fin 2) ℂ)
    (h : diagonal (fun i => (d i : ℂ)) = X * Xᴴ - Y * Yᴴ) :
    (Finset.univ.filter fun i => 0 < d i).card ≤ 2 ∧
    (Finset.univ.filter fun i => d i < 0).card ≤ 2 := by
  refine ⟨positive_count_le_two d X Y h, ?_⟩
  have hneg : diagonal (fun i => ((-d i : ℝ) : ℂ)) = Y * Yᴴ - X * Xᴴ := by
    rw [← neg_sub, ← h, diagonal_neg]
    simp only [Complex.ofReal_neg]
  simpa only [neg_pos] using positive_count_le_two (fun i => -d i) Y X hneg

end Birrell
