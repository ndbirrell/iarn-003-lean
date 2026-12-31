module

public import Birrell.StatApprox
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory Filter
noncomputable section

def density (x : ℝ) := Real.exp (-(x^2)/2) / Real.sqrt (2*Real.pi)

/-- The only normal-law facts needed alongside the external
distribution approximation are nonnegativity and the normal density. -/
structure NormalRef (Φ : ℝ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ Φ x
  deriv : ∀ x, HasDerivAt Φ (density x) x

variable {Φ : ℝ → ℝ}

theorem density_pos (x : ℝ) : 0 < density x := by unfold density; positivity

theorem NormalRef.mono (h : NormalRef Φ) : Monotone Φ :=
  monotone_of_deriv_nonneg (fun x => (h.deriv x).differentiableAt)
    fun x => (h.deriv x).deriv.symm ▸ (density_pos x).le

theorem NormalRef.slope (h : NormalRef Φ) (x y : ℝ) (e : x ≤ y) :
    Φ y - Φ x ≤ (y-x)/Real.sqrt (2*Real.pi) := by
  have a (t : ℝ) := ((hasDerivAt_id' t).div_const (Real.sqrt (2*Real.pi))).sub (h.deriv t)
  have m := monotone_of_deriv_nonneg (fun x => (a x).differentiableAt) (by
    intro t
    rw [(a t).deriv,sub_nonneg,density]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
      (Real.sqrt_nonneg _))
  have r := m e
  simp only [Pi.sub_apply] at r
  rw [sub_div]
  linarith

/-- A compact proof of the required Mills bound. On [-4,-2] the
derivative of Φ(x)-(x+4)φ(x)/5 is (x+2)^2 φ(x)/5. -/
theorem NormalRef.tail (h : NormalRef Φ) :
    2 * Real.exp (-2) / (5 * Real.sqrt (2*Real.pi)) ≤ Φ (-2) := by
  have d (x : ℝ) : HasDerivAt density (-x * density x) x := by
    have f := (((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp).div_const
      (Real.sqrt (2*Real.pi))
    convert f using 1
    · rfl
    · simp only [Pi.neg_apply,Pi.pow_apply,density]
      ring
  have a (x : ℝ) := (h.deriv x).sub
    (((((hasDerivAt_id' x).add_const 4).div_const 5)).mul (d x))
  have m := monotone_of_deriv_nonneg (fun x => (a x).differentiableAt) (by
    intro t
    rw [(a t).deriv]
    have p := mul_nonneg (sq_nonneg (t+2)) (density_pos t).le
    linarith)
  have r := m (by norm_num : (-4:ℝ) ≤ -2)
  simp only [Pi.sub_apply,Pi.mul_apply] at r
  rw [show density (-2) = Real.exp (-2) / Real.sqrt (2*Real.pi) by norm_num [density]] at r
  rw [show 2 * Real.exp (-2) / (5 * Real.sqrt (2*Real.pi)) =
    2/5*(Real.exp (-2)/Real.sqrt (2*Real.pi)) by ring]
  linarith [h.nn (-4)]

theorem tail_numeric : 0.0215963 < 2 * Real.exp (-2) / (5 * Real.sqrt (2*Real.pi)) := by
  have r : Real.sqrt (2*Real.pi) < 2.50663 := by
    rw [Real.sqrt_lt (by positivity) (by norm_num)]
    linarith [Real.pi_lt_d6]
  have p : Real.exp 2 < 7.38906 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  rw [Real.exp_neg,lt_div_iff₀ (by positivity),← div_eq_mul_inv,
    lt_div_iff₀ (Real.exp_pos _)]
  linarith [mul_lt_mul r p.le (Real.exp_pos _) (by norm_num)]

end
end Birrell.Stat
