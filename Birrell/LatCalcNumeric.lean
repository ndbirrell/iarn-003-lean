module

public import Birrell.LatCalcCoords

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
noncomputable section


/-- The supporting line to the square root at a positive rational square. -/
private theorem upper_root {x : ℝ} (hx : 0 ≤ x) (a : ℝ) (ha : 0 < a) :
    Real.sqrt x ≤ (x+a^2)/(2*a) := by
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [Real.sq_sqrt hx,sq_nonneg (Real.sqrt x-a)]

/-- Rational enclosures at the published penalty, with the lower bound
from one explicit latitude and the upper bound valid at every latitude. -/
theorem numeric_lower : (0.78367054121 : ℝ) < payoff (1/5) 0.1492294 := by
  have a : (0.571820041540 : ℝ) < Real.sqrt (sz 0.1492294/3) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num [sz]
  have b : (0.988802602229 : ℝ) < Real.sqrt (1-0.1492294^2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  unfold payoff win rad
  linarith only [a,b]

theorem numeric_upper {z : ℝ} (hz : 0 ≤ z) (hl : z ≤ 1/3) :
    payoff (1/5) z < (0.78367054122 : ℝ) := by
  have a := upper_root (sz_pos hz hl).le 0.571820043594 (by norm_num)
  have b := upper_root (by nlinarith : 0 ≤ 1-z^2) 0.988802597096 (by norm_num)
  unfold payoff win rad
  unfold sz at a ⊢
  have h := (le_div_iff₀ (by norm_num : (0:ℝ)<2*0.571820043594)).mp a
  have k := (le_div_iff₀ (by norm_num : (0:ℝ)<2*0.988802597096)).mp b
  linarith only [h,k,sq_nonneg (z-0.149229434011),hz,hl]

theorem numeric {z : ℝ} (hz : 0 ≤ z) (hl : z ≤ 1/3)
    (hmax : ∀ t : ℝ, 0 ≤ t → t ≤ 1/3 → payoff (1/5) t ≤ payoff (1/5) z) :
    0.78367054121 < payoff (1/5) z ∧ payoff (1/5) z < 0.78367054122 :=
  ⟨numeric_lower.trans_le (hmax _ (by norm_num) (by norm_num)),numeric_upper hz hl⟩

end
end Birrell.Lat
