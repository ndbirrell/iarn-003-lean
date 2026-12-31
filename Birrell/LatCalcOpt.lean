module

public import Birrell.LatCalcSlope

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
noncomputable section


theorem slope_zero : 0 < slope 0 := by
  rw [slope_eq,winSlope,latSlope,lat]
  norm_num [sz]

theorem slope_end : slope umax = 0 := by
  have h : lat umax = 1/3 := lat_u (by norm_num) le_rfl
  rw [slope_eq,winSlope,h]
  ring

theorem slope_cont : ContinuousOn slope (Set.Icc 0 umax) := by
  have c : Continuous lat := by unfold lat;fun_prop
  intro a ha
  obtain ⟨p,q⟩ := lat_range ha.1 ha.2
  have t := ha.2.trans umax_quarter
  have r := ha.1
  have d : 0 < 2*J a - 1 := by
    have u := Real.sqrt_pos.mpr (sz_pos p q)
    unfold J win
    linarith
  have f : 0 < 2-a^2 := by nlinarith
  apply ContinuousAt.continuousWithinAt
  unfold slope
  have cj : Continuous J := by unfold J win sz; fun_prop
  fun_prop (disch:=positivity)

theorem umax_pos : 0 < umax := by
  have p := (u_range (by norm_num : (0:ℝ) ≤ 1/3) le_rfl).1
  have c : lat umax = 1/3 := lat_u (by norm_num) le_rfl
  apply lt_of_le_of_ne p
  intro e
  change 0 = umax at e
  rw [← e] at c
  norm_num [lat] at c

theorem stationary {γ : ℝ} (hg : 0 < γ) :
    ∃ a : ℝ, 0 < a ∧ a < umax ∧ slope a = 2*γ*a := by
  let F := fun a => slope a - 2*γ*a
  have c : ContinuousOn F (Set.Icc 0 umax) := slope_cont.sub (by fun_prop)
  have h₁ : F umax < 0 := by
    rw [show F umax = slope umax - 2*γ*umax by rfl,slope_end]
    have u := umax_pos
    linarith only [show 0 < 2*γ*umax by positivity]
  have h₂ : 0 < F 0 := by simpa [F] using slope_zero
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc' umax_pos.le c
    (show (0:ℝ) ∈ Set.Icc (F umax) (F 0) from ⟨h₁.le,h₂.le⟩)
  refine ⟨a,lt_of_le_of_ne ha.1 ?_,lt_of_le_of_ne ha.2 ?_,sub_eq_zero.mp e⟩
  · intro h; rw [← h] at e; exact h₂.ne' e
  · intro h; rw [h] at e; exact h₁.ne e

theorem maximizer {γ : ℝ} (hg : 0 < γ) :
    ∃ z : ℝ, 0 < z ∧ z < 1/3 ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1/3 → win t ≤ win z + 2*γ*u z * (u t-u z)) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1/3 →
        payoff γ t ≤ payoff γ z ∧ (payoff γ t = payoff γ z → t=z)) := by
  obtain ⟨a,ha,hb,e⟩ := stationary hg
  obtain ⟨p,q⟩ := lat_range ha.le hb.le
  have h := u_lat ha.le hb.le
  have l : 0 < lat a := by
    have k := hb.le.trans umax_quarter
    have q : 0 < 2-a^2 := by nlinarith
    unfold lat; positivity
  have r : lat a < 1/3 := lt_of_le_of_ne q (by
    intro g
    rw [g] at h
    exact hb.ne h.symm)
  have d (t : ℝ) (ht : 0 ≤ t) (hl : t ≤ 1/3) :
      win t ≤ win (lat a) + 2*γ*u (lat a) * (u t-u (lat a)) := by
    rw [h,← e]
    exact tangent ha.le hb.le ht hl
  refine ⟨lat a,l,r,d,?_⟩
  intro t ht hl
  have strong : payoff γ t + γ*(u t-u (lat a))^2 ≤ payoff γ (lat a) := by
    rw [payoff_eq γ ht hl,payoff_eq γ p q]
    linarith only [d t ht hl]
  constructor
  · linarith only [strong,mul_nonneg hg.le (sq_nonneg (u t - u (lat a)))]
  · intro k
    have x : u t=u (lat a) := by
      by_contra ne
      linarith only [k,strong,mul_pos hg (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    rw [← lat_u ht hl,x,h]

end
end Birrell.Lat
