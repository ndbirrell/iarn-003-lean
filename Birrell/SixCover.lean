module

public import Birrell.SixChord
public import Birrell.SixZero

@[expose] public section
set_option autoImplicit false
namespace Birrell.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {π : Fin D → ℝ}

/-- Concavity follows by mixing the two optimal monitored procedures,
using the same weights for the two rates and for the game score. -/
theorem zero_concave (G : Game d) (hd : D < d) (hp : Prior π) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (optimum G π 0) := by
  refine ⟨convex_Icc 0 1,?_⟩
  intro x hx y hy a b ha hb h
  obtain ⟨m,v,hx',hm,hv⟩ := (monitor_maximum G hd hp le_rfl hx.1).1
  obtain ⟨n,w,hy',hn,hw⟩ := (monitor_maximum G hd hp le_rfl hy.1).1
  have mix' := (convex_convexHull ℝ (singleTrial G π)) hx' hy' ha hb h
  have av : 0 ≤ a*x+b*y := add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  apply (monitor_maximum G hd hp le_rfl av).2
  refine ⟨a*m+b*n,a*v+b*w,mix',?_,?_⟩
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hm) (mul_nonpos_of_nonneg_of_nonpos hb hn)
  · exact add_le_add (mul_le_mul_of_nonneg_left hv ha) (mul_le_mul_of_nonneg_left hw hb)

theorem zero_covers (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D) (γ : ℝ) :
    Covers (Phi (game d γ) 2 0) (low π hD) (nextPr π hD) (optimum (game d γ) π 0) := by
  have hd : D < d := by omega
  obtain ⟨p,q,_⟩ := first_pair hp hD
  have l := pass_two dim hp (plane_zero_point γ (d := d) (by omega))
  have m := pass_three dim hp hD (three_zero_point γ (d := d) (by omega))
  have r := pass_four dim hp hD γ
  exact ⟨zero_concave _ hd hp,
    attainable hd hp le_rfl le_rfl l le_rfl le_rfl,
    attainable hd hp le_rfl p.le m le_rfl le_rfl,
    attainable hd hp le_rfl (add_pos p q).le r le_rfl le_rfl,
    attainable hd hp le_rfl zero_le_one r le_rfl (pair_le_one hp hD)⟩

end
end Birrell.Six
