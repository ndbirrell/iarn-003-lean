module

public import Birrell.AttBase

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Att
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d n : ℕ}

theorem weights_gram {A : M d 4} {X : M n 4} (ha : WeightedFour A)
    (he : Xᴴ*X=Aᴴ*A) : WeightedFour X := by
  intro i
  have h := congrArg (fun Y : M 4 4 => Y i i) he
  simp only [Matrix.mul_apply,conjTranspose_apply,show ∀ z : ℂ, star z * z = Complex.normSq z by
    intro z
    rw [mul_comm,Complex.star_def,Complex.mul_conj],← Complex.ofReal_sum,Complex.ofReal_inj] at h
  exact h.trans (ha i)

/-- A contraction from the column coordinate space onto the span of a
rectangular array, without a full-rank hypothesis. -/
theorem span_contraction (V : M d n) : ∃ T : M d n, ‖T‖ ≤ 1 ∧ T * (Tᴴ * V) = V := by
  let h := posSemidef_conjTranspose_mul_self V
  let U : M n n := h.isHermitian.eigenvectorUnitary
  let s := h.isHermitian.eigenvalues
  have hU : U * Uᴴ = 1 := h.isHermitian.eigenvectorUnitary.property.2
  have hG : (V*U)ᴴ*(V*U) = Matrix.diagonal fun i => (s i : ℂ) := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ]
    exact spectral_diag h.isHermitian
  obtain ⟨T,ht,he,hf⟩ := column_polar _ s h.eigenvalues_nonneg hG
  refine ⟨T,ht,?_⟩
  have hv : T * (Tᴴ * (V*U)) = V*U := by
    rw [← he,← Matrix.mul_assoc Tᴴ,hf]
  have hmul := congrArg (fun W : M d n => W * Uᴴ) hv
  simpa only [Matrix.mul_assoc,hU,Matrix.mul_one] using hmul

end
end Birrell.Decode.Att
