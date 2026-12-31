module

public import Birrell.Paper2Statement

/-! A full qutrit reflection is determined up to sign by a unit column.
Every traceless Hermitian qutrit operator admits such an optimal signing,
including operators with a kernel. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

/-- Index the exceptional eigenvalue of a nonconstant triple of signs. -/
private theorem exceptional_sign (d : Fin 3 → ℝ) (hs : ∀ i, d i = 1 ∨ d i = -1)
    (ht : (∑ i, d i) = 1 ∨ (∑ i, d i) = -1) :
    ∃ (k : Fin 3) (e : ℝ), (e = 1 ∨ e = -1) ∧ ∀ i, d i = if i = k then e else -e := by
  simp only [Fin.sum_univ_three] at ht
  rcases hs 0 with a|a <;> rcases hs 1 with b|b <;> rcases hs 2 with c|c
  · norm_num [a,b,c] at ht
  · refine ⟨2,-1,Or.inr rfl,?_⟩
    intro i; fin_cases i <;> norm_num [a,b,c]
  · refine ⟨1,-1,Or.inr rfl,?_⟩
    intro i; fin_cases i <;> norm_num [a,b,c]
  · refine ⟨0,1,Or.inl rfl,?_⟩
    intro i; fin_cases i <;> norm_num [a,b,c]
  · refine ⟨0,-1,Or.inr rfl,?_⟩
    intro i; fin_cases i <;> norm_num [a,b,c]
  · refine ⟨1,1,Or.inl rfl,?_⟩
    intro i; fin_cases i <;> norm_num [a,b,c]
  · refine ⟨2,1,Or.inl rfl,?_⟩
    intro i; fin_cases i <;> norm_num [a,b,c]
  · norm_num [a,b,c] at ht

/-- The exceptional eigenvector gives a rank-one projector. -/
theorem full_column {H : M 3 3} (h : Full H) :
    ∃ (v : M 3 1) (e : ℝ), (e = 1 ∨ e = -1) ∧ vᴴ * v = 1 ∧
      H = (e : ℂ) • ((2:ℂ) • (v * vᴴ) - 1) := by
  let V := h.1.eigenvectorUnitary
  let W : M 3 3 := V
  let d := h.1.eigenvalues
  have hv : Wᴴ * W = 1 := V.property.1
  have hw : W * Wᴴ = 1 := V.property.2
  have rep : H = spectralMat V d := spectral_rep h.1
  have eig : Wᴴ * H * W = Matrix.diagonal fun i => (d i : ℂ) := spectral_diag h.1
  have hs (i : Fin 3) : d i = 1 ∨ d i = -1 := by
    have sq : (Wᴴ * H * W) * (Wᴴ * H * W) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ W Wᴴ, hw,
        Matrix.mul_one, Matrix.mul_assoc Wᴴ H H, h.2.1, Matrix.mul_one, hv]
    rw [eig, diagonal_mul_diagonal] at sq
    have e := congrArg (fun B : M 3 3 => (B i i).re) sq
    have eq : (d i)^2 = 1 := by simpa [pow_two, Complex.mul_re] using e
    exact sq_eq_one_iff.mp eq
  have tr := h.2.2
  rw [rep, spectral_trace] at tr
  obtain ⟨k,e,he,signs⟩ := exceptional_sign d hs (by
    rcases tr with t|t
    · left; simpa only [Complex.ofReal_re,Complex.one_re] using congrArg Complex.re t
    · right; simpa only [Complex.ofReal_re,Complex.neg_re,Complex.one_re] using congrArg Complex.re t)
  let u : M 3 1 := of fun i _ => if i = k then 1 else 0
  have unit : uᴴ * u = 1 := by
    ext i j : 2
    rw [Subsingleton.elim i j]
    simp [Matrix.mul_apply,u]
  have diag : (Matrix.diagonal fun i => (d i : ℂ)) =
      (e : ℂ) • ((2:ℂ) • (u * uᴴ) - 1) := by
    ext i j : 2
    by_cases ij : i = j
    · subst j
      by_cases ik : i = k <;>
        simp [Matrix.mul_apply,u,signs,ik]
      ring
    · by_cases ik : i = k
      · have jk : j ≠ k := by rw [← ik]; exact Ne.symm ij
        simp [Matrix.mul_apply,u,ij,jk]
      · simp [Matrix.mul_apply,u,ij,ik]
  refine ⟨W*u,e,he,?_,?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, hv,
      Matrix.one_mul, unit]
  · rw [rep, spectralMat, diag]
    change W * _ * Wᴴ = _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, hw, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

private theorem matching_sign (d : Fin 3 → ℝ) (ht : (∑ i, d i) = 0) :
    ∃ s : Fin 3 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      ((∑ i, s i) = 1 ∨ (∑ i, s i) = -1) ∧ (∀ i, s i * d i = |d i|) := by
  rw [Fin.sum_univ_three] at ht
  rcases le_total 0 (d 0) with a|a <;> rcases le_total 0 (d 1) with b|b
  case' inl.inl => refine ⟨![1,1,-1],?_,?_,?_⟩
  case' inl.inr =>
    rcases le_total 0 (d 2) with c|c
    case' inl => refine ⟨![1,-1,1],?_,?_,?_⟩
    case' inr => refine ⟨![1,-1,-1],?_,?_,?_⟩
  case' inr.inl =>
    rcases le_total 0 (d 2) with c|c
    case' inl => refine ⟨![-1,1,1],?_,?_,?_⟩
    case' inr => refine ⟨![-1,1,-1],?_,?_,?_⟩
  case' inr.inr => refine ⟨![-1,-1,1],?_,?_,?_⟩
  all_goals
    first
    | solve | norm_num [Fin.sum_univ_three]
    | intro i
      fin_cases i <;> norm_num <;>
        first | exact (abs_of_nonneg (by linarith)).symm | exact (abs_of_nonpos (by linarith)).symm

/-- The trace-norm optimum is attained by a full reflection, even for
the zero operator. -/
theorem qutrit_sign {A : M 3 3} (ha : A.IsHermitian) (ht : A.trace = 0) :
    ∃ H : M 3 3, Full H ∧ (H*A).trace.re = traceNorm A := by
  let V := ha.eigenvectorUnitary
  let d := ha.eigenvalues
  have rep : A = spectralMat V d := spectral_rep ha
  rw [rep, spectral_trace] at ht
  obtain ⟨s,hs,htr,hprod⟩ := matching_sign d (by
    simpa only [Complex.ofReal_re,Complex.zero_re] using congrArg Complex.re ht)
  refine ⟨spectralMat V s,⟨spectral_herm V s, spectral_refl V hs,?_⟩,?_⟩
  · rw [spectral_trace]
    rcases htr with e|e <;> simp [e]
  · rw [rep, sign_product V hprod, traceNorm]

end
end Birrell
