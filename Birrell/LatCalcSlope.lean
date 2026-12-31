module

public import Birrell.LatCalcCoords
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
noncomputable section


variable {a b z t : ℝ}

def winSlope (z : ℝ) := (1-3*z)/(32 * Real.sqrt (sz z/3))
def latSlope (a : ℝ) := 2*(1-a^2) / Real.sqrt (2-a^2)
def slope (a : ℝ) := (1-3*lat a)*(1-a^2)/(16*(2*J a-1)*Real.sqrt (2-a^2))

theorem win_tangent (hz : 0 ≤ z) (hl : z ≤ 1/3) (ht : 0 ≤ t) (hk : t ≤ 1/3) :
    win t ≤ win z + winSlope z*(t-z) := by
  have q := Real.sqrt_pos.mpr (sz_pos hz hl)
  have n := Real.sq_sqrt (sz_pos hz hl).le
  have r := Real.sq_sqrt (sz_pos ht hk).le
  have c : sz t / 3 - sz z / 3 ≤ (1 - 3*z)*(t-z)/8 := by
    unfold sz; nlinarith [sq_nonneg (t-z)]
  rw [win,win,winSlope,div_mul_eq_mul_div]
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [n,r,c,sq_nonneg (Real.sqrt (sz t / 3)-Real.sqrt (sz z / 3))]

theorem lat_tangent (ha : 0 ≤ a) (hb : a ≤ umax) (hk : 0 ≤ b) (hl : b ≤ umax) :
    lat b ≤ lat a + latSlope a*(b-a) := by
  have q := hb.trans umax_quarter
  have r := hl.trans umax_quarter
  have p : 0 < 2-a^2 := by nlinarith
  have j := Real.sq_sqrt p.le
  have k := Real.sq_sqrt (by nlinarith : 0 ≤ 2-b^2)
  have t : Real.sqrt (2-a^2)*Real.sqrt (2-b^2) ≤ 2-a*b := by
    linarith only [j,k,sq_nonneg (a-b),sq_nonneg (Real.sqrt (2-a^2)-Real.sqrt (2-b^2))]
  rw [lat,lat,latSlope,div_mul_eq_mul_div]
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left t hk,
    congrArg (fun q => a*q) j,mul_nonneg ha (sq_nonneg (b-a))]

theorem slope_eq (a : ℝ) : slope a = winSlope (lat a) * latSlope a := by
  rw [slope,winSlope,latSlope,J,win,show 2*(1/2+Real.sqrt (sz (lat a)/3)/2)-1 =
    Real.sqrt (sz (lat a)/3) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem slope_nonneg (ha : 0 ≤ a) (hb : a ≤ umax) : 0 ≤ slope a := by
  have k := hb.trans umax_quarter
  have p : 0 ≤ 1-3*lat a := by linarith [(lat_range ha hb).2]
  have r : 0 ≤ 1-a^2 := by nlinarith
  rw [slope_eq,winSlope,latSlope]
  positivity

theorem tangent (ha : 0 ≤ a) (hb : a ≤ umax) (ht : 0 ≤ t) (hl : t ≤ 1/3) :
    win t ≤ J a + slope a * (u t-a) := by
  obtain ⟨p,q⟩ := lat_range ha hb
  have r : 0 ≤ winSlope (lat a) := div_nonneg (by linarith) (by positivity)
  obtain ⟨k,l⟩ := u_range ht hl
  have t' := lat_tangent ha hb k l
  rw [lat_u ht hl] at t'
  rw [slope_eq,J,mul_assoc]
  exact (win_tangent p q ht hl).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (by linarith only [t']) r))

theorem lat_deriv (ha : 0 ≤ a) (hb : a ≤ umax) : HasDerivAt lat (latSlope a) a := by
  have h := hb.trans umax_quarter
  have p : 0 < 2-a^2 := by nlinarith
  have r := hasDerivAt_id' a
  apply (r.mul (((r.pow 2).const_sub 2).sqrt p.ne')).congr_deriv
  norm_num [latSlope,Pi.pow_apply]
  field_simp
  nlinarith [Real.sq_sqrt p.le]

theorem win_deriv (hz : 0 ≤ z) (hl : z ≤ 1/3) : HasDerivAt win (winSlope z) z := by
  have p := sz_pos hz hl
  have d : HasDerivAt (fun t => sz t / 3) ((1-3*z)/8) z := by
    apply (((((((hasDerivAt_id' z).const_mul 3).const_sub 1).pow 2).div_const 16).const_sub 1).div_const 3).congr_deriv
    norm_num;ring
  apply (((d.sqrt p.ne').div_const 2).const_add ((1:ℝ)/2)).congr_deriv
  unfold winSlope
  have q := Real.sqrt_pos.mpr p
  field_simp
  ring

theorem J_deriv (ha : 0 ≤ a) (hb : a ≤ umax) : HasDerivAt J (slope a) a := by
  obtain ⟨p,q⟩ := lat_range ha hb
  rw [slope_eq]
  exact (win_deriv p q).comp a (lat_deriv ha hb)

end
end Birrell.Lat
