module

public import Birrell.Inertia
public import Birrell.SignChoice
public import Birrell.SpectralSign

/-! Balanced signing of a difference of two two-column Gram products.
This module is independent of the game and of the qutrit ceiling. -/
@[expose] public section

set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A W O : Matrix ι ι ℂ}

/-- The simultaneous spectral form specifies the two multiplicities, even
when some eigenvalues of the signed mean vanish. -/
structure BalancedSign (A W : Matrix ι ι ℂ) : Prop where
  herm : W.IsHermitian
  traceless : W.trace = 0
  involution : W * W = 1
  product : W * A = CFC.abs A
  basis : ∃ (V : unitary (Matrix ι ι ℂ)) (d s : ι → ℝ),
    A = spectralMat V d ∧ W = spectralMat V s ∧
    (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ i, s i * d i = |d i|) ∧
    (Finset.univ.filter fun i => s i = 1).card = 2 ∧
    (Finset.univ.filter fun i => s i = -1).card = 2

theorem BalancedSign.observable (h : BalancedSign A W) : BinaryObservable W :=
  reflection_observable h.herm h.involution

theorem BalancedSign.optimal (h : BalancedSign A W) :
    (W*A).trace.re = traceNorm A := by rw [h.product, traceNorm]

theorem BalancedSign.commutes (h : BalancedSign A W) : W*A = A*W := by
  obtain ⟨V,d,s,e,f,_⟩ := h.basis
  rw [e,f,spectral_mul,spectral_mul]
  exact congrArg (spectralMat V) (funext fun i => mul_comm _ _)

theorem BalancedSign.dominates (h : BalancedSign A W) (ho : BoundedDiagonal O) :
    (O*A).trace.re ≤ (W*A).trace.re := by
  have ha : A.IsHermitian := by
    obtain ⟨V,d,_,e,_⟩ := h.basis
    rw [e]
    exact spectral_herm V d
  rw [h.optimal]
  exact trace_le_traceNorm ha ho

/-- A spectral basis change preserves the difference-of-Grams representation. -/
theorem signed_inertia (X Y : Matrix ι (Fin 2) ℂ)
    (ha : A.IsHermitian) (h : A = X*Xᴴ - Y*Yᴴ) :
    (Finset.univ.filter fun i => 0 < ha.eigenvalues i).card ≤ 2 ∧
    (Finset.univ.filter fun i => ha.eigenvalues i < 0).card ≤ 2 := by
  let V : Matrix ι ι ℂ := ha.eigenvectorUnitary
  apply diagonal_inertia ha.eigenvalues (Vᴴ*X) (Vᴴ*Y)
  have e : Vᴴ * A * V = Matrix.diagonal fun i => (ha.eigenvalues i : ℂ) :=
    spectral_diag ha
  rw [← e, h]
  simp only [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The balanced-signing step of Appendix B. The two factors need not
have full rank or orthogonal columns. No normalisation is needed here. -/
theorem balanced_sign (four : Fintype.card ι = 4)
    (X Y : Matrix ι (Fin 2) ℂ) (h : A = X*Xᴴ - Y*Yᴴ) :
    ∃ W, BalancedSign A W := by
  have ha : A.IsHermitian := by
    rw [h]
    exact (isHermitian_mul_conjTranspose_self X).sub (isHermitian_mul_conjTranspose_self Y)
  obtain ⟨hp,hn⟩ := signed_inertia X Y ha h
  obtain ⟨s,hs,z,em,cp,cn⟩ := sign_choice ha.eigenvalues four hp hn
  let V := ha.eigenvectorUnitary
  refine ⟨spectralMat V s, spectral_herm _ _, ?_, spectral_refl V hs, ?_, ?_⟩
  · rw [spectral_trace, z, Complex.ofReal_zero]
  · exact (congrArg (fun B => spectralMat V s * B) (spectral_rep ha)).trans
      ((sign_product V em).trans (congrArg CFC.abs (spectral_rep ha).symm))
  · exact ⟨V,ha.eigenvalues,s,spectral_rep ha,rfl,hs,em,cp,cn⟩

end
end Birrell
