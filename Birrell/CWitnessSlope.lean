module
public import Birrell.DecodeBase
public import Birrell.PriceDomain
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Birrell.Decode
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section

def eStar : ℝ := 71/1675

/-- The determinant and second moment are for M, not 4M. -/
def pStar : ℝ := 1/2 + Real.sqrt (2*(722653/4020000) +
  8 * Real.sqrt (4925853/48122080000)) / 2

theorem pStar_lower : 8318388/10000000 < pStar := by
  have h := Real.le_sqrt_of_sq_le
    (show (1011739086/100000000000 : ℝ)^2 ≤ 4925853/48122080000 by norm_num)
  have b := Real.le_sqrt_of_sq_le
    (show (66367761/100000000 : ℝ)^2 ≤ 2*(722653/4020000) +
      8*Real.sqrt (4925853/48122080000) by linarith)
  unfold pStar
  linarith

theorem C_cut : C (21/1000) < 2*(79156137/100000000+19/20*(21/1000))-1 := by
  unfold C S
  rw [Real.sqrt_lt] <;> norm_num

/-- Exact secant estimate for the binary ceiling. -/
theorem ceiling_secant {y : ℝ} (hl : 0 ≤ y) (hh : y ≤ 21/1000) :
    R y - 19/20*y < 79156137/100000000 := by
  have h : C y < 2*(79156137/100000000+19/20*y)-1 := by
    unfold C S
    rw [Real.sqrt_lt] <;> nlinarith [mul_nonneg hl (sub_nonneg.mpr hh),sq_nonneg (21/1000-y)]
  unfold R
  linarith

theorem secant_margin :
    87/10000000 < pStar - 19/20*eStar - (R (21/1000) - 19/20*(21/1000)) := by
  unfold eStar
  linarith [pStar_lower,ceiling_secant (y := 21/1000) (by norm_num) le_rfl]

/-- Supporting slopes are strictly larger than the stated cutoff. -/
theorem AppendixC_secant {Φ : ℝ → ℝ} {y b : ℝ} (hl : 0 ≤ y) (hh : y ≤ 21/1000)
    (ceiling : Φ y ≤ R y) (witness : pStar ≤ Φ eStar)
    (support : ∀ x ∈ Set.Icc (0:ℝ) 1, Φ x ≤ Φ y + b*(x-y)) : 19/20 < b := by
  have gap : 79157/100000 < pStar - 19/20*eStar := by unfold eStar; linarith [pStar_lower]
  have ge : 0 < eStar-y := by unfold eStar; linarith
  have hs := support eStar (by norm_num [eStar,Set.mem_Icc])
  by_contra! h
  linarith [mul_le_mul_of_nonneg_right h ge.le,ceiling_secant hl hh]

end
end Birrell.Decode
