module

public import Birrell.SixThreeBounds
public import Birrell.SixPrior

@[expose] public section
set_option autoImplicit false
namespace Birrell.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {γ M V : ℝ} {π : Fin 1 → ℝ}

/-- Proposition 7, the three-dimensional formula. Up to the auxiliary
budget V, replacing plane play by the full-rank solution never hurts. -/
theorem three_formula (hp : Prior π) (hg : 0 ≤ γ) (hm : 0 ≤ M) (hv : 0 ≤ V)
    (lt : V < 1) :
    optimum (game 3 γ) π M V =
      (1-V)*Phi (game 3 γ) 2 (min 1 (M/(1-V))) + (7/8)*V := by
  have l := sub_pos.mpr lt
  let x := min 1 (M/(1-V))
  have hx : 0 ≤ x := le_min zero_le_one (div_nonneg hm l.le)
  have mx := rank_maximum (game 3 γ) (k := 2) (by decide) (by decide) hx
  apply le_antisymm
  · obtain ⟨u,z,_,uv,hz,cm,hs⟩ := three_parts hp hg hm hv
    have q := rank_cost hz
    have qx : z.1 ≤ x := by
      refine le_min q.2 ((le_div_iff₀ l).mpr ?_)
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left uv 1) q.1).trans cm
    have up : z.2 ≤ Phi (game 3 γ) 2 x := mx.2 ⟨z.1,hz,qx⟩
    have cp : z.2 ≤ 7/8 := (plane_qutrit hg hz).1
    apply hs.trans
    change (1-u)*z.2+u*(7/8) ≤ (1-V)*Phi (game 3 γ) 2 x + (7/8)*V
    linarith only [mul_nonneg (sub_nonneg.mpr uv) (sub_nonneg.mpr cp),
      mul_le_mul_of_nonneg_left up l.le]
  · obtain ⟨q,hq,qx⟩ := mx.1
    have t := pass_two (d := 3) (D := 1) rfl hp hq
    have r : ((0:ℝ),1,7/8) ∈ observed (game 3 γ) π := by
      rw [only_prior hp]; exact three_monitored γ
    rw [mul_comm (7/8:ℝ) V]
    apply attainable (by decide) hp hm hv (mix t r hv lt.le)
    · rw [blend,mul_zero,add_zero,mul_comm]
      exact (le_div_iff₀ l).mp (qx.trans (min_le_right _ _))
    · simp [blend]

theorem three_endpoint (hp : Prior π) (hg : 0 ≤ γ) (hm : 0 ≤ M) :
    optimum (game 3 γ) π M 1 = 7/8 := by
  refine le_antisymm (three_upper hp hg hm zero_le_one) ?_
  rw [only_prior hp]
  exact attainable (by decide) (uniform_prior (by decide)) hm zero_le_one
    (three_monitored γ) hm le_rfl

theorem three_threshold (hp : Prior π) (hg : 0 ≤ γ) (hm : 0 ≤ M)
    (hv : V ∈ Set.Icc (0:ℝ) 1) :
    optimum (game 3 γ) π M V = 7/8 ↔ 1 ≤ 4*M+V := by
  rcases hv.2.eq_or_lt with rfl|lt
  · exact iff_of_true (three_endpoint hp hg hm) (by linarith)
  have l := sub_pos.mpr lt
  have hx : 0 ≤ min 1 (M/(1-V)) := le_min zero_le_one (div_nonneg hm l.le)
  rw [three_formula hp hg hm hv.1 lt]
  have eq : ∀ s : ℝ, (1-V)*s+(7/8)*V = 7/8 ↔ s=7/8 := by
    intro s
    constructor
    · intro e
      exact mul_left_cancel₀ l.ne' (show (1-V)*s = (1-V)*(7/8) by linarith)
    · intro e; rw [e]; ring
  rw [eq,(plane_ceiling hg hx).2,le_min_iff,le_div_iff₀ l]
  constructor
  · rintro ⟨_,h⟩; linarith
  · intro h; constructor <;> linarith

/-- Paper 2, Proposition 7 for one auxiliary. -/
theorem proposition7_three (hp : Prior π) (hg : 0 < γ)
    (hm : M ∈ Set.Icc (0:ℝ) 1) (hv : V ∈ Set.Icc (0:ℝ) 1) :
    (V < 1 → optimum (game 3 γ) π M V =
      (1-V)*Phi (game 3 γ) 2 (min 1 (M/(1-V))) + (7/8)*V) ∧
    (optimum (game 3 γ) π M V = 7/8 ↔ 1 ≤ 4*M+V) :=
  ⟨three_formula hp hg.le hm.1 hv.1,three_threshold hp hg.le hm.1 hv⟩

end
end Birrell.Six
