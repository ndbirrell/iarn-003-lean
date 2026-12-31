module

public import Birrell.SixChord

@[expose] public section
set_option autoImplicit false
namespace Birrell.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {a p q V X : ℝ}

/-- The chord is a supporting line when rank three lies on it or
below it. Otherwise the two adjacent segments have decreasing slopes.
Their extensions are valid supporting lines, including at the join. -/
theorem hull_upper (hp : 0 < p) (hq : 0 < q) (ha : a < 7/8) (cap : X ≤ 1)
    (h : ∀ c b : ℝ, 0 ≤ b → a ≤ c → 7/8 ≤ c+b*p → 1 ≤ c+b*(p+q) → X ≤ c+b*V) :
    X ≤ hullValue a p q V := by
  have d := add_pos hp hq
  unfold hullValue
  split
  · exact cap
  split
  next steep =>
    split
    · let b := (7/8-a)/p
      have e : b*p = 7/8-a := div_mul_cancel₀ _ hp.ne'
      have r : 1 ≤ a+b*(p+q) := by
        have t : 1/8 ≤ b*q := by
          rw [show b*q = (7/8-a)*q/p by unfold b; ring]
          apply (le_div_iff₀ hp).mpr
          linarith
        linarith only [e,t]
      have u := h a b (div_nonneg (sub_pos.mpr ha).le hp.le) le_rfl (by linarith) r
      apply u.trans_eq
      unfold b blend
      ring
    · let b := (1/8)/q
      let c := 7/8-b*p
      have e : b*q = 1/8 := div_mul_cancel₀ _ hq.ne'
      have r : a ≤ c := by
        have t : b*p ≤ 7/8-a := by
          rw [show b*p = (1/8)*p/q by unfold b; ring]
          apply (div_le_iff₀ hq).mpr
          linarith
        unfold c
        linarith only [t]
      have u := h c b (by unfold b; positivity) r (by unfold c; linarith)
        (by unfold c; linarith only [e])
      apply u.trans_eq
      unfold c b blend
      ring
  next flat =>
    let b := (1-a)/(p+q)
    have r : 7/8 ≤ a+b*p := by
      rw [show b*p = (1-a)*p/(p+q) by unfold b; ring,← sub_le_iff_le_add']
      apply (le_div_iff₀ d).mpr
      linarith only [flat]
    have e : b*(p+q) = 1-a := div_mul_cancel₀ _ d.ne'
    have u := h a b (div_nonneg (by linarith) d.le) le_rfl r (by linarith)
    apply u.trans_eq
    unfold b blend
    ring

end
end Birrell.Six
