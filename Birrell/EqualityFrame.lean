module

public import Birrell.QutritDecoding

/-! Rigidity of the frame operator at the first-parity optimum of Theorem 3. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

/-- The squared deviations left by the tangent inequalities vanish at equality. -/
private theorem spectrum_at_equality (t u w : ℝ) (s h r : Fin 3 → ℝ)
    (hw : 0 ≤ w) (ha : t+u+w=3) (hb : ∀ j, s j + h j - r j = 1)
    (hi : ∀ j, w ≤ h j)
    (hsq : t^2 + u^2 + w^2 + (∑ j, (s j ^ 2 + h j ^ 2 + r j ^ 2)) = 12)
    (he : (∑ j, s j) - w = 9/2) : t = 3/2 ∧ u = 3/2 ∧ w = 0 := by
  have b (j : Fin 3) : 4*s j + w - 7/2 ≤ s j ^ 2 + h j ^ 2 + r j ^ 2 := by
    linarith only [hb j, hi j, sq_nonneg (s j - 3/2), sq_nonneg (h j),
      sq_nonneg (r j - 1/2)]
  rw [Fin.sum_univ_three] at hsq he
  have bound : (t-3/2)^2 + (u-3/2)^2 + w^2 ≤ -4*w := by
    linarith only [ha,hsq,he,b 0,b 1,b 2]
  have a := sq_nonneg (t-3/2)
  have c := sq_nonneg (u-3/2)
  have d := sq_nonneg w
  refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ?_),sub_eq_zero.mp (sq_eq_zero_iff.mp ?_),?_⟩
  all_goals linarith only [a,c,d,hw,bound]

/-- Turn the diagonal equality into a rank-one complement by unitary conjugation. -/
private theorem plane_at_equality {A : M 3 3} (a : QSpec A)
    (h : a.d 0 = 3/2 ∧ a.d 1 = 3/2 ∧ a.d 2 = 0) :
    ∃ Q : M 3 3, RayProjector Q ∧ A = (3/2:ℂ) • (1-Q) := by
  let W : M 3 3 := a.V
  let u : M 3 1 := of fun i _ => if i = 2 then 1 else 0
  have hv : Wᴴ * W = 1 := a.V.property.1
  have hw : W * Wᴴ = 1 := a.V.property.2
  have unit : uᴴ * u = 1 := by
    ext i j : 2
    rw [Subsingleton.elim i j]
    simp [Matrix.mul_apply,u]
  have diag : (Matrix.diagonal fun i => (a.d i : ℂ)) =
      (3/2 : ℂ) • (1 - u * uᴴ) := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,u,h.1,h.2.1,h.2.2]
  refine ⟨(W*u)*(W*u)ᴴ, ⟨W*u,?_,rfl⟩, a.rep.trans ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, hv,
      Matrix.one_mul, unit]
  · rw [spectralMat, diag]
    change W * _ * Wᴴ = _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, hw, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- Equality forces the three projectors to sum to three halves of a plane. -/
theorem equality_frame {P : Fin 3 → M 3 3} (hp : ∀ j, RayProjector (P j))
    (a : QSpec (frameSum P)) (b : ∀ j, QSpec (frameCut P j))
    (he : (∑ j, (b j).d 0) - a.d 2 = 9/2) :
    ∃ Q : M 3 3, RayProjector Q ∧ frameSum P = (3/2:ℂ) • (1-Q) := by
  apply plane_at_equality a
  refine spectrum_at_equality (a.d 0) (a.d 1) (a.d 2) (fun j => (b j).d 0)
    (fun j => (b j).d 1) (fun j => -(b j).d 2)
    (a.nonneg (frame_psd hp) 2) ?_ ?_ ?_ ?_ he
  · rw [← a.trace_eq, frame_trace hp]
    norm_num
  · intro j
    rw [sub_neg_eq_add, ← (b j).trace_eq, cut_trace hp j, Complex.one_re]
  · intro j
    obtain ⟨v,_,hv⟩ := hp j
    exact qutrit_interlace a.lower v (b j).V (b j).d
      (by rw [← hv]; exact (b j).rep) ((b j).order (by decide))
  · simp only [neg_sq, ← a.square_eq, ← fun j => (b j).square_eq]
    exact frame_squares hp

end
end Birrell
