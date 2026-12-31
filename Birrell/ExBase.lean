module

public import Birrell.DecodeTheorem

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

def critical : ℝ := (2 - Real.sqrt 3)/4

def L3 (e : ℝ) : ℝ :=
  (max (Real.sqrt (2*(1-e)) - 1 - Real.sqrt (2*e)) 0)^2/3

def tiltLoss (e t : ℝ) : ℝ :=
  (max (Real.sqrt (2*(1-e)-t) - Real.sqrt (1+t) - Real.sqrt (2*e)) 0)^2/3

theorem tilt_zero (e : ℝ) : tiltLoss e 0 = L3 e := by simp [tiltLoss,L3]

theorem L3_nonneg (e : ℝ) : 0 ≤ L3 e := by unfold L3; positivity

end
end Birrell.Decode
