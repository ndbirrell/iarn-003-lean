module

public import Birrell.EightLottery
public import Birrell.EightSupport
public import Birrell.EightPlane

@[expose] public section
set_option autoImplicit false
namespace Birrell.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {γ y b : ℝ}

/-- A line supporting the actual plane game on the full budget interval. -/
def Supports (d : ℕ) (γ y b : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, Phi (game d γ) 2 x ≤ Phi (game d γ) 2 y + b*(x-y)

/-- The Appendix C secant bound applied within one ambient dimension.
All supports satisfy the strict slope inequality. -/
theorem support_slope (hd : 4 ≤ d) (hg : 0 ≤ γ)
    (hy : 0 ≤ y) (hi : y ≤ 21/1000) (h : Supports d γ y b) :
    19/20 < b :=
  Decode.AppendixC_secant (Φ := Phi (game d γ) 2) hy hi
    (phi_ceiling (by omega) hg hy (by linarith)) (phi_witness hd γ) h

/-- At every strictly positive budget in the claimed range a finite
support exists, even at a corner of the plane value function. -/
theorem steep_support (hd : 4 ≤ d) (hg : 0 ≤ γ)
    (hy : 0 < y) (hi : y ≤ 21/1000) :
    ∃ b : ℝ, 19/20 < b ∧ Supports d γ y b := by
  obtain ⟨s,h⟩ := support_exists (game d γ) (by decide : 0 < 2) (by omega) hy (by linarith)
  exact ⟨s,support_slope hd hg hy.le hi h,h⟩

theorem Supports.line (h : Supports d γ y b) :
    PlaneLine d γ (Phi (game d γ) 2 y - b*y) b := by
  intro x hx
  linarith only [h x hx]

theorem intercept_lt_one (hd : 2 ≤ d) (hg : 0 ≤ γ)
    (hy : 0 < y) (hb : 19/20 ≤ b) :
    Phi (game d γ) 2 y - b*y < 1 :=
  (sub_lt_self _ (mul_pos (by linarith : 0 < b) hy)).trans_le
    (phi_le_one hg (by decide) hd hy.le)

end
end Birrell.Eight
