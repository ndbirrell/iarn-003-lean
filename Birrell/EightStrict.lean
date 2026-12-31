module

public import Birrell.EightTheorem

@[expose] public section
set_option autoImplicit false
namespace Birrell.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {γ a b p x : ℝ}

/-- Keep the strict numerical margin supplied by the planar pole and
trine strategy. It matters for equality of the rank weights. -/
theorem strict_intercept (hd : 4 ≤ d) (hb : 0 ≤ b) (h : PlaneLine d γ a b) :
    7795/10000 < a := by
  have u := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have v := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have t := h.test hd hb (pole_density u) Decode.Tilt.plane.1 Decode.Tilt.plane.2
    (pole_binary u v) (pole_null u) (pole_zero u)
  rw [pole_cost,pole_success u,mul_zero,add_zero] at t
  have l : 559/250 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith only [l,t]

/-- The two endpoint bounds of Lemma 4 pass to the rank-three value
function, including when a maximizing strategy uses less than x. -/
theorem middle_lines (hd : 3 ≤ d) (hg : 0 ≤ γ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Phi (game d γ) 3 x ≤ 895775/1000000 + 19/20*x ∧
    Phi (game d γ) 3 x ≤ 88975/100000 + 9/8*x := by
  have both (z : ℝ × ℝ) (hz : z ∈ singleRank (game d γ) 3) :
      z.2 ≤ 895775/1000000 + 19/20*z.1 ∧ z.2 ≤ 88975/100000 + 9/8*z.1 := by
    obtain ⟨ρ,P,E,F,L,hρ,hp,hr,he,hl,rfl⟩ := singleRank_iff.mp hz
    have s := lemma4 (ρ := ρ) (P := P) (E := E) (F := F)
      (fun i => (hρ i).1) (fun i => (hρ i).2) hp.isSelfAdjoint hp.isIdempotentElem hr
      (fun j => (he j).1) (fun j => (he j).2.1) (fun j => (he j).2.2)
    have u := sub_le_self (paperSuccess ρ E F) (mul_nonneg hg (loss_nonneg hρ hl))
    exact ⟨u.trans s.1,u.trans s.2.1⟩
  have pass (a b : ℝ) (hb : 0 ≤ b)
      (h : ∀ z ∈ singleRank (game d γ) 3, z.2 ≤ a+b*z.1) :
      Phi (game d γ) 3 x ≤ a+b*x :=
    (price_iff_line (by decide) hd hb).mp ((price_on_components (by decide) hd hb).mpr h) x hx
  exact ⟨pass _ _ (by norm_num) fun z hz => (both z hz).1,
    pass _ _ (by norm_num) fun z hz => (both z hz).2⟩

/-- The third rank is strictly below the supporting price even when
the supporting slope is exactly 19/20. -/
theorem middle_strict (hd : 4 ≤ d) (hg : 0 ≤ γ) (hb : 19/20 ≤ b)
    (h : PlaneLine d γ a b) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Phi (game d γ) 3 x < (1+a)/2+b*x := by
  obtain ⟨h₁,h₂⟩ := middle_lines (d := d) (by omega) hg hx
  have nb : 0 ≤ b := by linarith
  by_cases l : 9/8 ≤ b
  · linarith only [h₂,strict_intercept hd nb h,mul_le_mul_of_nonneg_right l hx.1]
  have pw := Decode.pStar_lower.trans_le (h.witness hd nb)
  rcases le_total (Decode.eStar/2) x with le|ge
  · have r := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr le)
    unfold Decode.eStar at r pw
    linarith only [r,pw,h₁]
  · have r := mul_nonneg (sub_nonneg.mpr (not_le.mp l).le) (sub_nonneg.mpr ge)
    unfold Decode.eStar at r pw
    linarith only [r,pw,h₂]

end
end Birrell.Eight
