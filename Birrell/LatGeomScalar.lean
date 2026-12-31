module

public import Birrell.LatDefs

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open scoped ComplexConjugate
noncomputable section


/- The last one-variable correction. At r = 1 the difference
is a sum of two even powers of t-1. -/
private theorem unit_cost {r z t : ℝ}
    (hzero : 0 ≤ z) (hthird : z ≤ 1/3)
    (hr : 0 ≤ r) (sum : r^2+z^2=1) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    0 ≤ (3*r-t)^2*(1+t)^2/8 + 2*t^2-4*t + 6*z := by
  have le : r ≤ 1 := by nlinarith
  have l : 1-r ≤ z^2 := by nlinarith
  have m : (6-2*t)*(1+t) ≤ 8 := by nlinarith [sq_nonneg (t-1)]
  have n : (3+3*r-2*t)*(1+t) ≤ 8 := by nlinarith
  have diff : ((3-t)^2-(3*r-t)^2)*(1+t)^2 ≤ 3*(1-r)*(1+t)*8 := by
    have h := mul_le_mul_of_nonneg_left n
      (show 0 ≤ 3*(1-r)*(1+t) by have := sub_nonneg.mpr le;positivity)
    linarith only [h]
  have c : 3*(1-r)*(1+t) ≤ 9*z^2 := by
    nlinarith [mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr le)]
  have e : 9*z^2 ≤ 3*z := by nlinarith
  linarith only [diff,c,e,hzero,sq_nonneg (t-1),sq_nonneg ((t-1)^2)]

private theorem parallel_case {r z w a b : ℝ}
    (hz : 0 ≤ z) (ht : z ≤ 1/3)
    (hr : 11/12 ≤ r) (sum : r^2+z^2=1)
    (hb : 0 < b) (hw : w^2+b^2=1)
    (ha : 0 ≤ a) (ha' : a ≤ 2*b) :
    0 ≤ (3*r-a)^2*(a+b)^2/8 + 2*a^2-4*a*b + 12*z*(1+w) := by
  have le : b ≤ 1 := by nlinarith
  let t := a/b
  have e : t*b=a := div_mul_cancel₀ _ hb.ne'
  have t0 : 0 ≤ t := div_nonneg ha hb.le
  have t2 : t ≤ 2 := (div_le_iff₀ hb).mpr ha'
  have d := unit_cost hz ht (by linarith : 0 ≤ r) sum t0 t2
  have k : a ≤ t := by nlinarith
  have m : (3*r-t)^2 ≤ (3*r-a)^2 := by nlinarith
  have s := mul_le_mul_of_nonneg_right m (sq_nonneg (1+t))
  have q : 0 ≤ ((3*r-a)^2*(1+t)^2/8 + 2*t^2-4*t + 6*z)*b^2 :=
    mul_nonneg (by linarith only [s,d]) (sq_nonneg b)
  have ww : b^2 ≤ 2*(1+w) := by nlinarith [sq_nonneg (w+1)]
  have id : (3*r-a)^2*(a+b)^2/8 + 2*a^2-4*a*b + 6*z*b^2 =
      ((3*r-a)^2*(1+t)^2/8 + 2*t^2-4*t + 6*z)*b^2 := by
    rw [← e]
    ring
  linarith only [q,id,mul_le_mul_of_nonneg_left ww hz]

/-- Scalar implication of the lower bound on transverse dispersion.
Here v = 16 V(k), a and b are the lengths of X and Y, h = -X · Y. -/
theorem planar_scalar {r z w a b h v : ℝ}
    (hz : 0 ≤ z) (ht : z ≤ 1/3)
    (hr : 0 ≤ r) (sum : r^2+z^2=1)
    (hb : 0 ≤ b) (hw : w^2+b^2=1)
    (ha : 0 ≤ a) (hh : h ≤ a*b)
    (hv : 0 ≤ v)
    (hc : (3*r^2-a^2-2*a*r)/2*(a^2+b^2+2*h)+2/3*(a^2+h)^2 ≤ v) :
    0 ≤ 3/4*v + 2*a^2 - 4*h + 12*z*(1+w) := by
  have ww : 0 ≤ 1+w := by nlinarith
  have hp := mul_nonneg hz ww
  rcases le_or_gt (2*b) a with e | e
  · linarith only [hv,hp,hh,mul_le_mul_of_nonneg_left e ha]
  have bpos : 0 < b := by linarith
  have rlo : 11/12 ≤ r := by nlinarith
  have e' := parallel_case hz ht rlo sum bpos hw ha e.le
  have q : 0 ≤ 4-3/2*((3*r^2-a^2-2*a*r)/2)-a^2-(a*b+h)/2 := by
    have bl : b ≤ 1 := by nlinarith
    have al : a ≤ 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left bl ha,mul_le_mul_of_nonneg_left rlo ha]
  linarith only [e',hc,mul_nonneg q (sub_nonneg.mpr hh)]

end
end Birrell.Lat

