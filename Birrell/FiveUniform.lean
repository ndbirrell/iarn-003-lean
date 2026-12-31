module

public import Birrell.FiveMiddle
public import Birrell.FivePlane

@[expose] public section
set_option autoImplicit false
namespace Birrell.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {γ a b : ℝ}

theorem PlaneLine.intercept (h : PlaneLine d γ a b) (hd : 4 ≤ d) (hb : 0 ≤ b) :
    7795/10000 ≤ a := by
  obtain ⟨ρ,P,E,F,L,hρ,hp,hr,he,hl,hc,hz,hs⟩ := plane_witness
  have t := h.test hd hb hρ hp hr he hl hz
  rw [hc,mul_zero,add_zero] at t
  exact hs.trans t

/-- Rank three is the only price between the plane and perfect play. -/
theorem uniform_many (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 ≤ γ)
    (ha : a < 1) (hb : 19/20 ≤ b) (h : PlaneLine d γ a b) :
    Valid (game d γ) (uniform D) a b ((1-a)*D/2) := by
  have nb : 0 ≤ b := by linarith
  have nd : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have nc : 0 ≤ (1-a)*D/2 := by have := sub_pos.mpr ha; positivity
  apply (valid_iff (by omega) (uniform_prior (by omega)) nb nc).mpr
  intro t
  rw [show d-D=2 by omega,uniform_missed,
    show (1-a)*D/2*(t.val/(D:ℝ)) = (1-a)*t.val/2 by field_simp]
  by_cases z : t.val = 0
  · rw [z,Nat.cast_zero,mul_zero,zero_div,add_zero,add_zero]
    exact (planeLine_iff (by omega) nb).mp h
  by_cases o : t.val = 1
  · rw [o,Nat.cast_one,mul_one,show a+(1-a)/2=(1+a)/2 by ring]
    exact middle_price hd hg hb h (h.intercept hd nb)
  · have t2 : (2:ℝ) ≤ t.val := by exact_mod_cast (by omega : 2 ≤ t.val)
    apply (any_price_le_one (by omega) (by omega) hg nb).trans
    linarith only [mul_le_mul_of_nonneg_left t2 (sub_nonneg.mpr ha.le)]

theorem uniform_three (hg : 0 ≤ γ) (ha : a ≤ 7/8) (hb : 0 ≤ b)
    (h : PlaneLine 3 γ a b) :
    Valid (game 3 γ) (uniform 1) a b (7/8-a) := by
  apply (valid_iff (by decide) (uniform_prior (by decide)) hb (sub_nonneg.mpr ha)).mpr
  intro t
  rw [uniform_missed]
  fin_cases t
  · simpa using (planeLine_iff (by decide) hb).mp h
  · simpa using (price_qutrit hg hb).le

/-- At zero game alarms it is possible to pass four orthogonal states
by sacrificing exactly two auxiliaries. -/
theorem four_monitored (γ : ℝ) (dim : d = D+2) (hd : 4 ≤ d) :
    (0,2/(D:ℝ),1) ∈ observed (game d γ) (uniform D) := by
  let t : Fin (D+1) := ⟨2,by omega⟩
  have p : ((0:ℝ),1) ∈ rankPairs (game d γ) (d-D+t.val) := by
    rw [show d-D+t.val = 4 by dsimp [t]; omega]
    exact subset_convexHull ℝ _ (four_point γ hd)
  simpa [tag,uniform_missed,t] using tag_mem (by omega) (uniform_prior (by omega)) t p

theorem three_monitored (γ : ℝ) :
    (0,1,7/8) ∈ observed (game 3 γ) (uniform 1) := by
  have p : ((0:ℝ),7/8) ∈ rankPairs (game 3 γ) 3 :=
    subset_convexHull ℝ _ (qutrit_point γ)
  simpa [tag,uniform_missed] using
    tag_mem (d := 3) (D := 1) (by decide) (uniform_prior (by decide)) (1 : Fin 2) p

end
end Birrell.Five
