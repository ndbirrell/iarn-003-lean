module

public import Birrell.NineMonitor

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}

open Lat in
theorem origin_latitude :
    0 ≤ lat 0.1058 ∧ lat 0.1058 ≤ 1/3 ∧ 0.78367 < payoff (1/5) (lat 0.1058) := by
  have a : (1.41022:ℝ) < Real.sqrt (2-0.1058^2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have b : Real.sqrt (2-0.1058^2) < 1.42 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have l : 0.1492 ≤ lat 0.1058 := by unfold lat; linarith
  have r : lat 0.1058 ≤ 1/3 := by unfold lat; linarith
  have c : 0 ≤ lat 0.1058 := by linarith
  have j : (0.5718175:ℝ) < Real.sqrt (sz (lat 0.1058)/3) := by
    rw [Real.lt_sqrt (by norm_num)]
    unfold sz
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 1-3*lat 0.1058)
      (show 1-3*lat 0.1058 ≤ 1-3*0.1492 by linarith) 2]
  have u : 0.1058 ≤ umax := by
    unfold umax Lat.u rad
    rw [Real.le_sqrt (by norm_num) (by
      have : Real.sqrt (1-(1/3:ℝ)^2) ≤ 1 := by
        rw [Real.sqrt_le_iff]; norm_num
      linarith)]
    have : Real.sqrt (1-(1/3:ℝ)^2) ≤ 0.95 := by
      rw [Real.sqrt_le_iff]; norm_num
    linarith
  refine ⟨c,r,?_⟩
  rw [payoff_eq (1/5) c r,u_lat (by norm_num) u,win]
  linarith

theorem score_origin (dim : d = D+2) (hd : 4 ≤ d) :
    ExactScore d D 0 (2*0.00680/D) := by
  obtain ⟨a,b,h⟩ := origin_latitude
  obtain ⟨ρ,P,E,F,R,c,j,k,r,n,x,y,w⟩ := Lat.realize_planar (d:=d) (by omega) a b
  have s := plane_play dim hd c j k r n x y w
  have f := combine (m:=0) (θ:=0.00680) dim hd (by norm_num) (by norm_num) (by simpa using s :
    Play d D (0/(1-0.00680)) 0 (Lat.win (Lat.lat 0.1058)) (1-Lat.rad (Lat.lat 0.1058)))
  apply f.match_score
  · unfold Lat.payoff at h
    unfold T0 p0 L0
    linarith
  · exact mul_nonneg (by norm_num) (w ▸ loss_nonneg c n)

end
end Birrell.Nine
