module

public import Birrell.LemmaFour

/-! Comparison constructions in Appendix B. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

/-- If three numbers in the unit interval in absolute value have the
first two moments of {1,-1,c}, both endpoints must occur. -/
private theorem recover_ends (d : Fin 3 → ℝ) (c : ℝ) (h : ∀ i, (d i)^2 ≤ 1)
    (ht : ∑ i, d i = c) (hs : ∑ i, d i * d i = 2 + c^2) :
    ∃ e : Equiv.Perm (Fin 3), (fun i => d (e i)) = ![1,-1,c] := by
  have n (i) : 0 ≤ 1 - d i := by nlinarith [h i]
  have p (i) : 0 ≤ 1 + d i := by nlinarith [h i]
  have z : (∏ i, (1-d i)) + (∏ i, (1+d i)) = 0 := by
    rw [← ht] at hs
    simp [Fin.prod_univ_succ,Fin.sum_univ_succ] at hs ⊢
    linarith only [hs]
  have n0 := Finset.prod_nonneg (s := Finset.univ) (fun i _ => n i)
  have p0 := Finset.prod_nonneg (s := Finset.univ) (fun i _ => p i)
  obtain ⟨a,_,ha⟩ := Finset.prod_eq_zero_iff.mp
    (show ∏ i, (1-d i) = 0 by linarith)
  obtain ⟨b,_,hb⟩ := Finset.prod_eq_zero_iff.mp
    (show ∏ i, (1+d i) = 0 by linarith)
  have ne : a ≠ b := by rintro rfl; linarith
  let s := Equiv.swap (0 : Fin 3) a
  let e := (Equiv.swap 1 (s.symm b)).trans s
  have e0 : e 0 = a := by
    have ne' : (0 : Fin 3) ≠ s.symm b := by
      intro hz
      have h' := congrArg s hz
      rw [Equiv.apply_symm_apply] at h'
      exact ne ((Equiv.swap_apply_left 0 a).symm.trans h')
    change s (Equiv.swap 1 (s.symm b) 0) = a
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) ne']
    exact Equiv.swap_apply_left _ _
  have e1 : e 1 = b := by simp [e]
  have sum := (Equiv.sum_comp e d).trans ht
  simp [Fin.sum_univ_succ,e0,e1] at sum
  refine ⟨e,?_⟩
  funext i
  fin_cases i <;> simp [e0,e1] <;> linarith

/-- The upper compression has eigenvalues +1,-1,-g with multiplicity,
including the two cases in which the off-diagonal column vanishes. -/
theorem compressed_spectrum (R : Readout) (j : Fin 3) :
    ∃ V : unitary (M 3 3), R.F j = spectralMat V ![1,-1,-R.g j] := by
  let V := (R.herm j).eigenvectorUnitary
  let d := (R.herm j).eigenvalues
  have rep : R.F j = spectralMat V d := spectral_rep (R.herm j)
  have hu := R.refl j
  unfold reflectionBlock at hu
  rw [fromBlocks_multiply] at hu
  have top := (fromBlocks_inj.mp (hu.trans fromBlocks_one.symm)).1
  have h : (1 - R.F j * R.F j).PosSemidef := by
    rw [← top,add_sub_cancel_left]
    exact posSemidef_self_mul_conjTranspose _
  have le (i) : (d i)^2 ≤ 1 := by
    have diag : (V : M 3 3)ᴴ * (R.F j * R.F j) * V =
        Matrix.diagonal fun i => (↑(d i*d i) : ℂ) := by
      have ht : (V : M 3 3)ᴴ * V = 1 := V.property.1
      rw [rep,spectral_mul,spectralMat,← Matrix.mul_assoc,← Matrix.mul_assoc,ht,
        Matrix.one_mul,Matrix.mul_assoc,ht,Matrix.mul_one]
    have k := h.conjTranspose_mul_mul_same (V : M 3 3)
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,diag,
      show (V : M 3 3)ᴴ * V = 1 from V.property.1] at k
    have hi := (Complex.nonneg_iff.mp (k.diag_nonneg (i := i))).1
    simpa [sq] using hi
  have t : ∑ i, d i = -R.g j := by
    have e := reflection_trace (R.balance j)
    rw [rep,spectral_trace] at e
    simpa using congrArg Complex.re e
  have s : ∑ i, d i*d i = 2+(-R.g j)^2 := by
    have u := congrArg Matrix.trace top
    rw [trace_add, trace_mul_comm (R.K j),rep,spectral_mul,spectral_trace,trace_one] at u
    have a := congrArg Complex.re u
    norm_num at a
    have k := (block_norms (R.herm j) (R.balance j) (R.refl j)).1
    unfold sqF hs at k
    linarith
  obtain ⟨e,he⟩ := recover_ends d _ le t s
  let U := (V : M 3 3).submatrix id e
  have hU : U ∈ unitary (M 3 3) := by
    constructor
    · change Uᴴ * U = 1
      unfold U
      rw [conjTranspose_submatrix, ← submatrix_mul _ _ e id e Function.bijective_id,
        show (V : M 3 3)ᴴ * V = 1 from V.property.1,submatrix_one_equiv]
    · change U * Uᴴ = 1
      unfold U
      rw [conjTranspose_submatrix,submatrix_mul_equiv,
        show (V : M 3 3) * (V : M 3 3)ᴴ = 1 from V.property.2]
      rfl
  refine ⟨⟨U,hU⟩,?_⟩
  let D := Matrix.diagonal (fun i => (d i : ℂ))
  rw [← he,rep]
  change (V : M 3 3) * D * (V : M 3 3)ᴴ = U * Matrix.diagonal _ * Uᴴ
  have hd : Matrix.diagonal (fun i => (d (e i) : ℂ)) = D.submatrix e e := by
    unfold D; rw [submatrix_diagonal_equiv]; rfl
  rw [hd]
  unfold U
  rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]
  rfl

end
end Birrell
