module

public import Birrell.LatDefs

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
noncomputable section


variable {a b z t : ℝ}

theorem rad_unit (hz : 0 ≤ z) (hl : z ≤ 1/3) :
    rad z ^ 2 = 1-z^2 ∧ 15/16 ≤ rad z ∧ rad z ≤ 1 := by
  have h : z^2 ≤ 1/9 := by nlinarith
  have p : 0 ≤ rad z := Real.sqrt_nonneg _
  have q : rad z ^ 2 = 1-z^2 := Real.sq_sqrt (by linarith)
  exact ⟨q,by nlinarith,by nlinarith [sq_nonneg z]⟩

theorem u_sq (hz : 0 ≤ z) (hl : z ≤ 1/3) : u z ^ 2 = 1-rad z :=
  Real.sq_sqrt (sub_nonneg.mpr (rad_unit hz hl).2.2)

theorem u_quarter (hz : 0 ≤ z) (hl : z ≤ 1/3) : u z ≤ 1/4 := by
  nlinarith [u_sq hz hl,(rad_unit hz hl).2.1]

theorem u_range (hz : 0 ≤ z) (hl : z ≤ 1/3) : 0 ≤ u z ∧ u z ≤ umax :=
  ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt (sub_le_sub_left (Real.sqrt_le_sqrt
    (sub_le_sub_left (by nlinarith : z^2 ≤ ((1:ℝ)/3)^2) _)) _)⟩

theorem umax_quarter : umax ≤ 1/4 := u_quarter (by norm_num) le_rfl

theorem lat_u (hz : 0 ≤ z) (hl : z ≤ 1/3) : lat (u z) = z := by
  have h := (u_range hz hl).1
  have r := (rad_unit hz hl).1
  apply (sq_eq_sq₀ (by unfold lat; positivity) hz).mp
  rw [lat,mul_pow,Real.sq_sqrt (by nlinarith [u_quarter hz hl]),u_sq hz hl]
  nlinarith

theorem lat_increases (ha : 0 ≤ a) (hb : b ≤ umax) (h : a ≤ b) : lat a ≤ lat b := by
  have l := ha.trans h
  have k := hb.trans umax_quarter
  apply (sq_le_sq₀ (by unfold lat; positivity) (by unfold lat; positivity)).mp
  simp only [lat,mul_pow,Real.sq_sqrt (by nlinarith : 0 ≤ 2-a^2),
    Real.sq_sqrt (by nlinarith : 0 ≤ 2-b^2)]
  nlinarith only [mul_nonneg (by nlinarith : 0 ≤ b^2-a^2) (by nlinarith : 0 ≤ 2-a^2-b^2)]

theorem lat_range (ha : 0 ≤ a) (hb : a ≤ umax) : 0 ≤ lat a ∧ lat a ≤ 1/3 := by
  have q : lat umax = 1/3 := lat_u (by norm_num) le_rfl
  exact ⟨by unfold lat; positivity,(lat_increases ha le_rfl hb).trans q.le⟩

theorem u_lat (ha : 0 ≤ a) (hb : a ≤ umax) : u (lat a) = a := by
  have h := hb.trans umax_quarter
  have z := lat_range ha hb
  have d : rad (lat a) = 1-a^2 := by
    apply (sq_eq_sq₀ (by unfold rad; positivity) (by nlinarith)).mp
    rw [(rad_unit z.1 z.2).1,lat,mul_pow,Real.sq_sqrt (by nlinarith)]
    ring
  apply (sq_eq_sq₀ (by unfold u; positivity) ha).mp
  rw [u_sq z.1 z.2,d,sub_sub_cancel]

theorem J_u (hz : 0 ≤ z) (hl : z ≤ 1/3) : J (u z) = win z := by
  rw [J,lat_u hz hl]

theorem payoff_eq (γ : ℝ) (hz : 0 ≤ z) (hl : z ≤ 1/3) :
    payoff γ z = win z - γ * u z ^ 2 := by rw [payoff,u_sq hz hl]

theorem sz_pos (hz : 0 ≤ z) (hl : z ≤ 1/3) : 0 < sz z / 3 := by
  unfold sz
  nlinarith

end
end Birrell.Lat
