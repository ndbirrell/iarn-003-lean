module

public import Birrell.MonitorDual
public import Birrell.CWitnessSlope

@[expose] public section
set_option autoImplicit false
namespace Birrell.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- The two rank-three bounds meet the desired bound at intermediate slopes.
Compare the cost with half the plane witness cost to choose the endpoint. -/
theorem rank_three_comparison {p q a b : ℝ}
    (hb : 19/20 ≤ b) (ha : 7795/10000 ≤ a)
    (hw : Decode.pStar ≤ a+b*Decode.eStar) (hq : 0 ≤ q)
    (h₁ : p ≤ 895775/1000000 + 19/20*q)
    (h₂ : p ≤ 88975/100000 + 9/8*q) :
    p ≤ (1+a)/2 + b*q := by
  by_cases h : 9/8 ≤ b
  · linarith only [h₂,ha,mul_le_mul_of_nonneg_right h hq]
  have pw := Decode.pStar_lower.trans_le hw
  rcases le_total (Decode.eStar/2) q with le|ge
  · have r := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr le)
    unfold Decode.eStar at r pw
    linarith only [r,pw,h₁]
  · have r := mul_nonneg (sub_nonneg.mpr (not_le.mp h).le) (sub_nonneg.mpr ge)
    unfold Decode.eStar at r pw
    linarith only [r,pw,h₂]

/-- Test an affine price on single components before allowing mixtures. -/
theorem price_on_components {d k : ℕ} {G : Game d} {a b : ℝ}
    (lo : 0 < k) (hi : k ≤ d) (hb : 0 ≤ b) :
    price G k b ≤ a ↔ ∀ z ∈ singleRank G k, z.2 ≤ a+b*z.1 := by
  rw [price_le_iff G lo hi hb]
  constructor
  · exact fun h z hz => h z (subset_convexHull ℝ _ hz)
  · intro h z hz
    have sub : singleRank G k ⊆ {u | u.2 ≤ a+b*u.1} := fun x hx => h x hx
    have cv : Convex ℝ {u : ℝ × ℝ | u.2 ≤ a+b*u.1} := by
      intro x hx y hy r s hr hs e
      change x.2 ≤ _ at hx
      change y.2 ≤ _ at hy
      change r*x.2+s*y.2 ≤ a+b*(r*x.1+s*y.1)
      linarith only [mul_le_mul_of_nonneg_left hx hr,mul_le_mul_of_nonneg_left hy hs,
        congrArg (fun t => t*a) e]
    exact convexHull_min sub cv hz

/-- A line throughout the game-only budget interval is exactly a price bound. -/
theorem price_iff_line {d k : ℕ} {G : Game d} {a b : ℝ}
    (lo : 0 < k) (hi : k ≤ d) (hb : 0 ≤ b) :
    price G k b ≤ a ↔ ∀ x ∈ Set.Icc (0:ℝ) 1, Phi G k x ≤ a+b*x := by
  constructor
  · intro h x hx
    apply sub_le_iff_le_add.mp
    exact ((price_maximum G lo hi hb).2 ⟨x,hx,rfl⟩).trans h
  · intro h
    obtain ⟨x,hx,e⟩ := (price_maximum G lo hi hb).1
    rw [← e]
    exact sub_le_iff_le_add.mpr (h x hx)

end
end Birrell.Five
