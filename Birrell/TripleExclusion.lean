module

public import Birrell.GramFrame
public import Birrell.ColumnPolar
public import Birrell.Parseval

/-! Zero loss for three labels by pulling back a coordinate measurement.
A contraction between two realisations of the same Gram matrix suffices,
even if the selected triple is linearly dependent. -/

@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

/-- Realisations of a common Gram matrix are related by a contraction
that is isometric on the columns. No inverse of the Gram matrix is used. -/
theorem gram_intertwiner {X : M 4 4} {Y : M 3 4} (h : Xᴴ * X = Yᴴ * Y) :
    ∃ T : M 3 4, (1 - Tᴴ * T).PosSemidef ∧ T * X = Y := by
  obtain ⟨V,d,_,hv,hx,hd,_⟩ := gram_frame X
  have hy : (Y * V)ᴴ * (Y * V) = Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [← hx, conjTranspose_mul, conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc Vᴴ Yᴴ, ← h, ← Matrix.mul_assoc Vᴴ Xᴴ, Matrix.mul_assoc]
  obtain ⟨U,hu,hux,huu⟩ := column_polar _ _ hd hx
  obtain ⟨W,hw,hwy,_⟩ := column_polar _ _ hd hy
  let T := W * Uᴴ
  have ht : ‖T‖ ≤ 1 := by
    apply (Matrix.l2_opNorm_mul _ _).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    simpa using mul_le_mul hw hu (norm_nonneg _) zero_le_one
  refine ⟨T, ?_, ?_⟩
  · have obs : BinaryObservable (Tᴴ * T) := by
      refine ⟨(posSemidef_conjTranspose_mul_self T).isHermitian, ?_⟩
      rw [Matrix.l2_opNorm_conjTranspose_mul_self]
      simpa using mul_le_mul ht ht (norm_nonneg _) zero_le_one
    have ha : (1 - Tᴴ * T).IsHermitian := Matrix.isHermitian_one.sub obs.1
    rw [ha.posSemidef_iff_eigenvalues_nonneg]
    intro i
    let V := ha.eigenvectorUnitary
    have hh : (V : M 4 4)ᴴ * (V : M 4 4) = 1 := V.property.1
    have hdiag := spectral_diag ha
    change (V : M 4 4)ᴴ * (1 - Tᴴ * T) * (V : M 4 4) = _ at hdiag
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hh] at hdiag
    have e := congrArg (fun B : M 4 4 => (B i i).re) hdiag
    simp at e
    exact e ▸ sub_nonneg.mpr (le_trans (le_abs_self _) (obs.bounded V i))
  · have e : T * X * V = Y * V := by
      rw [Matrix.mul_assoc, ← hux, ← hwy, show T = W * Uᴴ from rfl,
        Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, huu]
    simpa only [Matrix.mul_assoc, hv, Matrix.mul_one] using
      congrArg (fun Z => Z * Vᴴ) e

private def cyclicColumns (a b : ℝ) : M 3 4 :=
  !![0,0,b,a; 0,a,0,b; 0,b,a,0]

private def masked (A : M 4 4) : M 4 4 :=
  of fun i j => if j = 0 then 0 else A i j

/-- The two cyclic coordinates are already scaled by the square root
of the prior. Their squares sum to one quarter. -/
theorem triple_coordinates {v : ℝ} (lo : -(1/2) ≤ v) (hi : v ≤ 0) :
    ∃ a b : ℝ, a^2 + b^2 = 1/4 ∧ a*b = v/4 := by
  let x := Real.sqrt (1+2*v)
  let y := Real.sqrt (1-2*v)
  have hx : x^2 = 1+2*v := Real.sq_sqrt (by linarith)
  have hy : y^2 = 1-2*v := Real.sq_sqrt (by linarith)
  exact ⟨(x+y)/4, (x-y)/4, by linarith, by linarith⟩

private theorem cyclic_gram {A : M 4 4} {v a b : ℝ}
    (hn : ∀ i, (Aᴴ * A) i i = 1/4)
    (ho : ∀ i l : Fin 3, i ≠ l → (Aᴴ * A) i.succ l.succ = (↑v : ℂ)/4)
    (hs : a^2 + b^2 = 1/4) (hp : a*b = v/4) :
    (masked A)ᴴ * masked A = (cyclicColumns a b)ᴴ * cyclicColumns a b := by
  have hs' : (↑a : ℂ) * a + (↑b : ℂ) * b = 1/4 := by
    rw [← sq, ← sq]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hs]
    norm_num
  have hp' : (↑a : ℂ) * b = (↑v : ℂ)/4 := by exact_mod_cast hp
  ext i l
  cases i using Fin.cases
  · simp [masked, cyclicColumns, Matrix.mul_apply, Fin.sum_univ_three]
  cases l using Fin.cases
  · simp [masked, cyclicColumns, Matrix.mul_apply, Fin.sum_univ_three]
  rename_i i l
  have e : ((masked A)ᴴ * masked A) i.succ l.succ = (Aᴴ * A) i.succ l.succ := by
    simp [masked, Matrix.mul_apply]
  rw [e]
  by_cases h : i = l
  · subst l
    rw [hn]
    fin_cases i <;>
      simp [cyclicColumns, Matrix.mul_apply, Fin.sum_univ_three, hs', add_comm]
  · rw [ho i l h]
    fin_cases i <;> fin_cases l <;>
      first | contradiction | (simp [cyclicColumns, Matrix.mul_apply,
        Fin.sum_univ_three, mul_comm, hp'])

private def coord (j : Fin 3) : M 3 3 :=
  Matrix.diagonal fun i => if i = j then 1 else 0

private theorem pullback {X : M 4 4} {Y : M 3 4} (h : Xᴴ * X = Yᴴ * Y)
    (hz : ∀ j : Fin 3, Y j j.succ = 0) :
    ∃ D : Fin 3 → M 4 4, (∀ j, (D j).PosSemidef) ∧ (∑ j, D j) = 1 ∧
      ∀ j : Fin 3, (Xᴴ * D j * X) j.succ j.succ = 0 := by
  obtain ⟨T,hT,ht⟩ := gram_intertwiner h
  let D : Fin 3 → M 4 4 := fun j =>
    Tᴴ * coord j * T + if j = 0 then 1 - Tᴴ * T else 0
  refine ⟨D, ?_, ?_, ?_⟩
  · intro j
    have hcoord : (coord j).PosSemidef := by
      apply Matrix.posSemidef_diagonal_iff.mpr
      intro i
      split <;> simp
    apply (hcoord.conjTranspose_mul_mul_same T).add
    split
    · exact hT
    · exact Matrix.PosSemidef.zero
  · have c : (∑ j, coord j) = 1 := by
      ext i l
      simp [coord, Matrix.diagonal_apply, Matrix.one_apply, Matrix.sum_apply]
    simp only [D, Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum,
      c, Matrix.mul_one]
    simp
  · intro j
    have hslack : Xᴴ * (1 - Tᴴ * T) * X = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← Matrix.mul_assoc Xᴴ Tᴴ,
        ← conjTranspose_mul, Matrix.mul_assoc _ T X, ht, h, sub_self]
    have e : Xᴴ * D j * X = Yᴴ * coord j * Y := by
      unfold D
      rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc Xᴴ _ T,
        ← Matrix.mul_assoc Xᴴ Tᴴ, ← conjTranspose_mul, Matrix.mul_assoc _ T X, ht]
      split <;> simp [hslack]
    rw [e, Matrix.mul_apply]
    simp [coord, Matrix.mul_diagonal, hz]

/-- Three outcomes excluding the three selected labels. Input columns
include the prior square root, so the matched weighted probabilities vanish. -/
theorem triple_exclusion {A : M 4 4} {v : ℝ} (lo : -(1/2) ≤ v) (hi : v ≤ 0)
    (hn : ∀ i, (Aᴴ * A) i i = 1/4)
    (ho : ∀ i l : Fin 3, i ≠ l → (Aᴴ * A) i.succ l.succ = (↑v : ℂ)/4) :
    ∃ D : Fin 3 → M 4 4, (∀ j, (D j).PosSemidef) ∧ (∑ j, D j) = 1 ∧
      ∀ j : Fin 3, (D j * colOuter A A j.succ).trace = 0 := by
  obtain ⟨a,b,hs,hp⟩ := triple_coordinates lo hi
  have hz (j : Fin 3) : cyclicColumns a b j j.succ = 0 := by fin_cases j <;> rfl
  obtain ⟨D,hD,h1,hz'⟩ := pullback (cyclic_gram hn ho hs hp) hz
  refine ⟨D,hD,h1,fun j => ?_⟩
  have e := hz' j
  rw [Matrix.mul_assoc] at e
  simpa [Matrix.trace, Matrix.mul_apply, masked, colOuter, mul_assoc, mul_left_comm,
    mul_comm, Finset.mul_sum, Finset.sum_mul] using e

end
end Birrell

