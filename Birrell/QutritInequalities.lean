module

public import Birrell
public import Mathlib.Algebra.BigOperators.Fin

/-! Scalar estimates for the two parities of Theorem 3. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell

/-- Support each square by its tangent at the equality spectrum.
The first parity permits equality. -/
theorem first_parity (t u w : ℝ) (s h r : Fin 3 → ℝ)
    (hw : 0 ≤ w) (ha : t+u+w=3) (hb : ∀ j, s j + h j - r j = 1)
    (hi : ∀ j, w ≤ h j)
    (hsq : t^2 + u^2 + w^2 + (∑ j, (s j ^ 2 + h j ^ 2 + r j ^ 2)) = 12) :
    (∑ j, s j) - w ≤ 9/2 := by
  have a : 9/2 - 3*w ≤ t^2 + u^2 + w^2 := by
    linarith only [ha, sq_nonneg (t - 3/2), sq_nonneg (u - 3/2), sq_nonneg w]
  have b (j : Fin 3) : 4*s j + w - 7/2 ≤ s j ^ 2 + h j ^ 2 + r j ^ 2 := by
    linarith only [hb j, hi j, sq_nonneg (s j - 3/2), sq_nonneg (h j),
      sq_nonneg (r j - 1/2)]
  rw [Fin.sum_univ_three] at hsq ⊢
  linarith only [hsq, a, b 0, b 1, b 2, hw]

/-- For the second parity, a tangent to the concave summand at
the proposed threshold gives a strict contradiction. Its slope is
nonpositive for all t ≤ 3, so we need no separate restrictions on r. -/
theorem second_parity (t u w : ℝ) (r : Fin 3 → ℝ)
    (ha : t+u+w=3) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hvar : t^2 + u^2 + w^2 ≤ ∑ j, (t + (3-t)*r j - 2*r j ^ 2)) :
    t + (∑ j, r j) < 9/2 := by
  by_contra! bad
  rw [Fin.sum_univ_three] at bad hvar
  let x := 3/2 - t/3
  have lower : t^2 + (3-t)^2/2 ≤ t^2 + u^2 + w^2 := by
    rw [show 3-t = u+w by linarith only [ha]]
    linarith only [sq_nonneg (u-w)]
  have slope : 0 ≤ 4*x - (3-t) := by
    unfold x
    linarith only [ha, hu, hw]
  have delta : 0 ≤ r 0 + r 1 + r 2 - 3*x := by
    unfold x
    linarith only [bad]
  have upper : t^2 + u^2 + w^2 ≤ 3 * (t + (3-t)*x - 2*x^2) := by
    linarith only [hvar, mul_nonneg slope delta, sq_nonneg (r 0-x),
      sq_nonneg (r 1-x), sq_nonneg (r 2-x)]
  unfold x at upper
  linarith only [lower, upper, sq_nonneg (14*t - 27)]

end Birrell
