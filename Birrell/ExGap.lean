module

public import Birrell.ExThreshold
public import Birrell.ExPath
public import Birrell.ExTransfer

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology

variable {ν : Budget} {k : Count} {e γ p l r : ℝ}

theorem score_bound (h : strategy ν k e p l) (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (hg : 0 < γ) : p-γ*l ≤ optimum ν k e γ := by
  apply le_csSup _ (show p-γ*l ∈ attainable ν k e γ from ⟨p,l,h,rfl⟩)
  refine ⟨R e,?_⟩
  rintro _ ⟨v,w,hv,rfl⟩
  exact (sub_le_self _ (mul_nonneg hg.le hv.nonneg)).trans (hv.ceiling lo hi)

theorem optimum_le (v : Budget) (k : Count) (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (hg : 0 < γ) : optimum v k e γ ≤ R e := by
  have n : (attainable v k e γ).Nonempty := by
    cases k
    · exact ⟨_,_,_,three_at_ceiling v lo hi,rfl⟩
    · exact ⟨_,_,_,four_perfect v lo hi,rfl⟩
  apply csSup_le n
  rintro _ ⟨p,l,h,rfl⟩
  exact (sub_le_self _ (mul_nonneg hg.le h.nonneg)).trans (h.ceiling lo hi)

theorem theorem3_four (v : Budget) (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (hg : 0 < γ) : optimum v .four e γ = R e := by
  apply le_antisymm (optimum_le v .four lo hi hg)
  simpa using score_bound (four_perfect v lo hi) lo hi hg

theorem theorem3_loss (v : Budget) (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    IsLeast {l | strategy v .three e (R e) l} (L3 e) := by
  refine ⟨three_at_ceiling v lo hi,?_⟩
  intro l h
  change strategy v .three e (R e) l at h
  by_contra! hl
  have lt : e < critical := (loss_threshold lo hi).1.mp (h.nonneg.trans_lt hl)
  obtain ⟨k,_,z⟩ := strategy_slope (r:=(L3 e+l)/2) h lo (lt.trans critical_range.2)
    (by linarith [h.nonneg]) (by linarith)
  linarith

theorem gap_bounds (v : Budget) (lo : 0 ≤ e) (hi : e ≤ 1/2) (hg : 0 < γ) :
    0 ≤ optimizedGap v e γ ∧ optimizedGap v e γ ≤ γ * L3 e := by
  refine ⟨sub_nonneg.mpr (optimum_le v .three lo hi hg),?_⟩
  unfold optimizedGap
  linarith [score_bound (three_at_ceiling v lo hi) lo hi hg]

theorem theorem3_above (v : Budget) (he : critical ≤ e) (hi : e ≤ 1/2) (hg : 0 < γ) :
    optimizedGap v e γ = 0 := by
  have lo := critical_range.1.le.trans he
  obtain ⟨g,b⟩ := gap_bounds v lo hi hg
  rw [(loss_threshold lo hi).2.mpr he,mul_zero] at b
  exact le_antisymm b g

/-- Every loss level strictly below the fixed-score optimum gives a
positive, linear-in-penalty lower bound up to a positive cutoff. -/
theorem gap_cutoff (lo : 0 ≤ e) (lt : e < critical) (hr : 0 < r) (hl : r < L3 e) :
    ∃ η : ℝ, 0 < η ∧ ∀ (v : Budget) (γ : ℝ), 0 < γ →
      min γ η * r ≤ optimizedGap v e γ := by
  have hi := lt.trans critical_range.2
  obtain ⟨K,hk,h⟩ := trial_slope lo hi hr hl
  have cp := C_pos lo hi.le
  let a := K*(12*C e)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a⁻¹,by positivity,fun v γ hg => ?_⟩
  rw [optimizedGap,le_sub_comm]
  apply csSup_le (show (attainable v .three e γ).Nonempty from
    ⟨_,_,_,three_at_ceiling v lo hi.le,rfl⟩)
  rintro _ ⟨p,l,s,rfl⟩
  have z : r ≤ a*(R e-p)+l := by
    have t := s.support hi.le (r:=r) (s:=1) hk.le (by simpa using h v)
    unfold a;linarith
  let m := min γ a⁻¹
  have ma : m*a ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le).trans (inv_mul_cancel₀ ha.ne').le
  have dl := mul_le_mul_of_nonneg_right (show m ≤ γ from min_le_left _ _) s.nonneg
  have dp := mul_le_mul_of_nonneg_right ma (sub_nonneg.mpr (s.ceiling lo hi.le))
  have f := mul_le_mul_of_nonneg_left z (show 0 ≤ m by unfold m; positivity)
  change p-γ*l ≤ R e-m*r
  linarith

theorem theorem3_limit (v : Budget) (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    Tendsto (fun γ => optimizedGap v e γ/γ) (𝓝[>] 0) (𝓝 (L3 e)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases n : a < 0
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact n.trans_le (div_nonneg (gap_bounds v lo hi hγ).1 (show 0<γ from hγ).le)
    have lt := (loss_threshold lo hi).1.mp ((le_of_not_gt n).trans_lt ha)
    obtain ⟨r,ar,rl⟩ := exists_between ha
    obtain ⟨η,pos,h⟩ := gap_cutoff lo lt ((le_of_not_gt n).trans_lt ar) rl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pos)] with γ hγ g
    have z := h v γ hγ
    rw [min_eq_left (show γ < η from g).le,mul_comm] at z
    exact ar.trans_le ((le_div_iff₀ hγ).mpr z)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact lt_of_le_of_lt ((div_le_iff₀ hγ).mpr
      (by rw [mul_comm]; exact (gap_bounds v lo hi hγ).2)) hb

theorem theorem3_below (v : Budget) (lo : 0 ≤ e) (lt : e < critical) (hg : 0 < γ) :
    0 < optimizedGap v e γ ∧ optimizedGap v e γ < γ * L3 e := by
  have hi := lt.trans critical_range.2
  have pos := (loss_threshold lo hi.le).1.mpr lt
  obtain ⟨η,hη,b⟩ := gap_cutoff (r:=L3 e/2) lo lt (by linarith) (by linarith)
  refine ⟨lt_of_lt_of_le (by positivity) (b v γ hg),?_⟩
  obtain ⟨p,win,dp,ev⟩ := path v lo hi.le
  obtain ⟨u,neg,du⟩ := tilt_descent lo lt
  have stat := stationary dp.hasDerivAt (by
    filter_upwards [ev] with t h
    rw [win]
    exact h.ceiling lo hi.le)
  by_contra! h
  unfold optimizedGap at h
  have other := stationary (dp.hasDerivAt.sub (du.const_mul γ)) (by
    filter_upwards [ev] with t ht
    change p t - γ*tiltLoss e t ≤ p 0 - γ*tiltLoss e 0
    rw [win,tilt_zero]
    linarith [score_bound ht lo hi.le hg])
  nlinarith

end
end Birrell.Decode
