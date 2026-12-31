module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Birrell.ExTilt
public import Birrell.ExWin
public import Birrell.ExMean

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology

theorem critical_range : 0 < critical ∧ critical < 1/2 := by
  unfold critical
  constructor <;> nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem below_threshold {e : ℝ} (lo : 0 ≤ e) (_hi : e ≤ 1/2) :
    0 < Real.sqrt (2*(1-e)) - 1 - Real.sqrt (2*e) ↔ e < critical := by
  let y := Real.sqrt (2*e)
  let s := (Real.sqrt 3 - 1)/2
  have hs : 0 < s := by
    unfold s
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have ee : y^2 = 2*e := Real.sq_sqrt (by positivity)
  have ss : s^2 = 2*critical := by
    unfold s critical
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have id : 2*(1-e)-(1+y)^2=2*(s-y)*(s+y+1) := by
    unfold s
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have pos : 0 < s+y+1 := by linarith
  rw [show (0 < Real.sqrt (2*(1-e)) - 1 - Real.sqrt (2*e)) ↔
      1+y < Real.sqrt (2*(1-e)) by unfold y; constructor <;> intro <;> linarith,
    Real.lt_sqrt (by positivity),← sub_pos,id,mul_pos_iff_of_pos_right pos,
    mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<2),sub_pos]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

theorem loss_threshold {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    (0 < L3 e ↔ e < critical) ∧ (L3 e = 0 ↔ critical ≤ e) := by
  have pos := below_threshold lo hi
  unfold L3
  by_cases h : e < critical
  · rw [max_eq_left (pos.mpr h).le]
    have := pos.mpr h
    have l : 0 < (Real.sqrt (2*(1-e)) - 1 - Real.sqrt (2*e))^2 / 3 := by positivity
    exact ⟨iff_of_true l h,iff_of_false l.ne' (not_le.mpr h)⟩
  · rw [max_eq_right (le_of_not_gt (mt pos.mp h))]
    simp [h,le_of_not_gt h]

theorem tilt_descent {e : ℝ} (lo : 0 ≤ e) (lt : e < critical) :
    ∃ v : ℝ, v < 0 ∧ HasDerivAt (tiltLoss e) v 0 := by
  have hi := lt.trans critical_range.2
  let f := fun t : ℝ => Real.sqrt (2*(1-e)-t) - Real.sqrt (1+t) - Real.sqrt (2*e)
  have hp : 0 < f 0 := by simpa [f] using (below_threshold lo hi.le).mpr lt
  have da := HasDerivAt.sqrt (show HasDerivAt (fun t => 2*(1-e)-t) (-1) (0:ℝ) from (hasDerivAt_id' (0:ℝ)).const_sub (2*(1-e))) (by dsimp;linarith)
  have db := HasDerivAt.sqrt (show HasDerivAt (fun t => 1+t) 1 (0:ℝ) from (hasDerivAt_id' (0:ℝ)).const_add 1) (by norm_num)
  have hn : ∃ v, v < 0 ∧ HasDerivAt f v 0 := by
    refine ⟨_,?_,(da.sub db).sub_const (Real.sqrt (2*e))⟩
    simp only [sub_zero,add_zero,Real.sqrt_one]
    have := Real.sqrt_pos.mpr (show 0 < 2*(1-e) by linarith)
    apply sub_neg.mpr
    exact lt_trans (div_neg_of_neg_of_pos (by norm_num) (by positivity)) (by positivity)
  obtain ⟨v,hv,dv⟩ := hn
  have same : tiltLoss e =ᶠ[𝓝 0] fun t => (f t)^2/3 := by
    filter_upwards [dv.continuousAt.eventually (lt_mem_nhds hp)] with t ht
    exact congrArg (fun x : ℝ => x^2/3) (max_eq_left (show 0 < f t from ht).le)
  refine ⟨_,?_,((dv.pow 2).div_const 3).congr_of_eventuallyEq same⟩
  norm_num
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hv) (by norm_num)

/-- A two-sided local maximum forces stationarity. -/
theorem stationary {f : ℝ → ℝ} {v : ℝ} (h : HasDerivAt f v 0)
    (m : ∀ᶠ t in 𝓝 (0:ℝ), f t ≤ f 0) : v=0 := by
  have localMax : IsLocalMax f 0 := m
  exact localMax.hasDerivAt_eq_zero h

end
end Birrell.Decode
