module

public import Birrell.LatCalculus

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
noncomputable section


def ia (γ a h : ℝ) := J a - slope a*a + slope a^2/(4*γ) + slope a*h/Real.sqrt 3
def ib (a h : ℝ) := 1.52 + slope a/2 + slope a/(h*Real.sqrt 3)

private theorem local_support {γ a q p L : ℝ}
    (hg : 0 < γ) (ha : 0 ≤ a) (ht : a ≤ umax) (hl : 0 ≤ L)
    (loc : ∃ z, 0 ≤ z ∧ z ≤ 1/3 ∧ p ≤ win z+1.52*q ∧
      u z-q/2-2*Real.sqrt (q/3) ≤ Real.sqrt L) :
    p-γ*L ≤ J a - slope a*a + slope a^2/(4*γ) + 2*slope a*Real.sqrt (q/3) +
      (1.52+slope a/2)*q := by
  obtain ⟨z,hz,hb,r,e⟩ := loc
  have y : slope a * Real.sqrt L - γ*L ≤ slope a^2/(4*γ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have t := sq_nonneg (slope a-2*γ*Real.sqrt L)
    rw [sub_sq,mul_pow,Real.sq_sqrt hl] at t
    linarith only [t]
  have w := mul_le_mul_of_nonneg_left e (slope_nonneg ha ht)
  linarith only [r,w,y,tangent ha ht hz hb]

/-- The two scalar checks in the line recipe are imposed before averaging.
They guarantee coverage of every component above the local regime. -/
theorem recipe {γ a h q p L : ℝ} (hg : 0 < γ) (ha : 0 < a) (ht : a < umax)
    (hh : 0 < h) (hq : 0 ≤ q) (hl : 0 ≤ L)
    (localB : q ≤ 1/200 → ∃ z, 0 ≤ z ∧ z ≤ 1/3 ∧ p ≤ win z+1.52*q ∧
      u z-q/2-2*Real.sqrt (q/3) ≤ Real.sqrt L)
    (allB : p ≤ 1/2+Real.sqrt 3/6+(1/2+Real.sqrt 3/2)*q)
    (check1 : 1/2+Real.sqrt 3/6+(1/2+Real.sqrt 3/2)*(1/200) ≤ ia γ a h + ib a h*(1/200))
    (check2 : 1/2+Real.sqrt 3/2 ≤ ib a h) : p-γ*L ≤ ia γ a h + ib a h*q := by
  rcases le_total q (1/200) with small | large
  · have b := local_support hg ha.le ht.le hl (localB small)
    have t : 2*slope a*Real.sqrt (q/3) ≤ slope a*h/Real.sqrt 3 + slope a/(h*Real.sqrt 3)*q := by
      have c : 2*Real.sqrt q ≤ h + q/h := by
        apply sub_le_iff_le_add'.mp
        apply (le_div_iff₀ hh).mpr
        linarith only [sq_nonneg (h-Real.sqrt q),Real.sq_sqrt hq]
      have z := mul_le_mul_of_nonneg_left c (div_nonneg (slope_nonneg ha.le ht.le)
        (Real.sqrt_nonneg (3:ℝ)))
      rw [Real.sqrt_div hq]
      convert z using 1 <;> field_simp
    unfold ia ib
    linarith only [t,b]
  · have z := mul_le_mul_of_nonneg_right check2 (sub_nonneg.mpr large)
    linarith only [mul_nonneg hg.le hl,z,allB,check1]

/-- The tangent at the planar optimum yields the upper half of the
small-leakage expansion, with a coefficient valid even at large costs. -/
theorem upper_small {γ z q p L : ℝ} (hg : 0 < γ) (hz : 0 ≤ z) (ht : z ≤ 1/3)
    (hmax : ∀ t : ℝ, 0 ≤ t → t ≤ 1/3 → payoff γ t ≤ payoff γ z) (hq : 0 ≤ q) (hl : 0 ≤ L)
    (localB : q ≤ 1/200 → ∃ z, 0 ≤ z ∧ z ≤ 1/3 ∧ p ≤ win z+1.52*q ∧
      u z-q/2-2*Real.sqrt (q/3) ≤ Real.sqrt L)
    (one : p ≤ 1) :
    p-γ*L ≤ payoff γ z + 4*γ*u z*Real.sqrt (q/3) + (1.52+γ*u z+200*|1-payoff γ z|)*q := by
  obtain ⟨l,r,e,_⟩ := maximizer_stationary hg hz ht hmax
  rcases le_total q (1/200) with small | large
  · have b := local_support hg l.le r.le hl (localB small)
    have m : (2*γ*u z)^2/(4*γ) = γ*u z^2 := by field_simp;norm_num
    rw [J_u hz ht,e,m] at b
    have a := mul_nonneg (abs_nonneg (1-payoff γ z)) hq
    have k := payoff_eq γ hz ht
    linarith only [a,b,k]
  · have n := mul_le_mul_of_nonneg_left large (abs_nonneg (1-payoff γ z))
    linarith only [one,n,le_abs_self (1-payoff γ z),mul_nonneg hg.le hl,
      show 0 ≤ 4*γ*u z*Real.sqrt (q/3) by positivity,
      show 0 ≤ (1.52+γ*u z)*q by positivity]

end
end Birrell.Lat
