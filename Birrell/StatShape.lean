module

public import Birrell.StatPower
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The two kernels in the concentration argument for Appendix G.
Area bounds on every finite interval suffice for finite path spaces. -/
@[expose] public section
set_option autoImplicit false

namespace Birrell.Stat
open MeasureTheory Real
noncomputable section

def fE (y : ℝ) := if y < 0 then Real.exp (y/2) else 0
def fB (y : ℝ) := Real.exp (y/2) * max 0 ((3-Real.exp y)/2)

theorem fE_range (y : ℝ) : fE y ∈ Set.Icc (0:ℝ) 1 := by
  unfold fE
  split
  · exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem fE_shape (a b y : ℝ) (l : a ≤ y) (r : y ≤ b) :
    min (fE a) (fE b) ≤ fE y := by
  by_cases h : y < 0
  · apply min_le_of_left_le
    simp only [fE,ite_eq_left h,ite_eq_left (l.trans_lt h)]
    exact exp_le_exp.mpr (by linarith)
  · apply min_le_of_right_le
    simpa only [fE,ite_eq_right (not_lt.mpr ((not_lt.mp h).trans r)),ite_eq_right h] using
      (le_rfl : (0:ℝ) ≤ 0)

theorem fE_integrable (a b : ℝ) : IntervalIntegrable fE volume a b := by
  have c : Continuous (fun y : ℝ => Real.exp (y/2)) := by fun_prop
  exact intervalIntegrable_iff.mpr
    ((intervalIntegrable_iff.mp (c.intervalIntegrable a b)).indicator measurableSet_Iio)

/-- On the left of c we use a primitive, on the right the integrand vanishes. -/
private theorem cutoff {f F : ℝ → ℝ} {c a b : ℝ} (h : a ≤ b)
    (nn : ∀ y, 0 ≤ f y) (zero : ∀ y, c ≤ y → f y = 0)
    (hi : ∀ a b, IntervalIntegrable f volume a b)
    (cont : Continuous F) (pos : ∀ y, y ≤ c → 0 ≤ F y)
    (der : ∀ y, y < c → HasDerivAt F (f y) y) : (∫ y in a..b, f y) ≤ F c := by
  have tail (u : ℝ) (cu : c ≤ u) (ub : u ≤ b) : (∫ y in u..b, f y) = 0 := by
    rw [← intervalIntegral.integral_zero (a:=u) (b:=b) (μ:=volume) (E:=ℝ)]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ub]
    exact fun x hx => zero x (cu.trans hx.1)
  rcases le_total a c with ac | ca
  · have left : (∫ y in a..c, f y) ≤ F c := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ac cont.continuousOn
        (fun x hx => der x hx.2) (hi a c)]
      exact sub_le_self _ (pos a ac)
    apply le_trans _ left
    rcases le_total b c with bc | cb
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b c)]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg bc fun x _ => nn x)
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hi a c) (hi c b),
        tail c le_rfl cb,add_zero]
  · rw [tail a ca h]
    exact pos c le_rfl

private theorem t_der (y : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (u/2)) (Real.exp (y/2) * (1/2)) y :=
  ((hasDerivAt_id' y).div_const 2).exp

theorem fE_area (a b : ℝ) (h : a ≤ b) : (∫ y in a..b, fE y) ≤ 2 := by
  let F (u : ℝ) := 2 * Real.exp (u/2)
  have q : F 0 = 2 := by simp [F]
  refine le_trans (cutoff (c:=0) (F:=F) h (fun x => (fE_range x).1)
    (fun x hx => ite_eq_right (not_lt.mpr hx)) fE_integrable
    (by unfold F; fun_prop) (fun x _ => by unfold F; positivity) ?_) q.le
  intro y hy
  rw [fE,ite_eq_left hy]
  convert (t_der y).const_mul 2 using 1
  ring

private def poly (t : ℝ) := t*((3-t^2)/2)

private theorem tsq (y : ℝ) : Real.exp (y/2)^2 = Real.exp y := by
  rw [sq,← Real.exp_add,add_halves]

private theorem as_poly (y : ℝ) : fB y = max 0 (poly (Real.exp (y/2))) := by
  rw [fB,mul_max_of_nonneg _ _ (exp_pos _).le,mul_zero,poly,tsq]

theorem fB_range (y : ℝ) : fB y ∈ Set.Icc (0:ℝ) 1 := by
  rw [as_poly]
  refine ⟨le_max_left _ _,max_le zero_le_one ?_⟩
  unfold poly
  linarith only [mul_nonneg (sq_nonneg (Real.exp (y/2)-1))
    (show 0 ≤ Real.exp (y/2)+2 by positivity)]

private theorem rise {t u : ℝ} (ht : 0 ≤ t) (le : t ≤ u) (hu : u ≤ 1) :
    poly t ≤ poly u := by
  have q : 0 ≤ 3 - (u^2 + t*u + t^2) := by
    nlinarith [mul_le_mul (le.trans hu) hu (ht.trans le) (show (0:ℝ) ≤ 1 by norm_num)]
  unfold poly
  linarith only [mul_nonneg (sub_nonneg.mpr le) q]

private theorem fall {t u : ℝ} (ht : 1 ≤ t) (le : t ≤ u) : poly u ≤ poly t := by
  have q : 0 ≤ u^2 + t*u + t^2 - 3 := by nlinarith
  unfold poly
  linarith only [mul_nonneg (sub_nonneg.mpr le) q]

theorem fB_shape (a b y : ℝ) (l : a ≤ y) (r : y ≤ b) :
    min (fB a) (fB b) ≤ fB y := by
  simp only [as_poly]
  rcases le_total (Real.exp (y/2)) 1 with hy | hy
  · exact min_le_of_left_le (max_le_max le_rfl
      (rise (exp_pos _).le (exp_le_exp.mpr (by linarith)) hy))
  · exact min_le_of_right_le (max_le_max le_rfl (fall hy (exp_le_exp.mpr (by linarith))))

theorem fB_integrable (a b : ℝ) : IntervalIntegrable fB volume a b := by
  have h : Continuous fB := by unfold fB; fun_prop
  exact h.intervalIntegrable a b

private def primitive (y : ℝ) := 3*Real.exp (y/2) - Real.exp (y/2)^3/3

private theorem primitive_der (y : ℝ) (hy : y < Real.log 3) :
    HasDerivAt primitive (fB y) y := by
  have e : Real.exp y ≤ 3 := (exp_le_exp.mpr hy.le).trans_eq (exp_log (by norm_num))
  rw [fB,max_eq_right (by linarith),← tsq y]
  convert ((t_der y).const_mul 3).sub (((t_der y).pow 3).div_const 3) using 1
  · funext x
    simp only [primitive,Pi.sub_apply,Pi.pow_apply]
  · norm_num
    ring

theorem fB_area (a b : ℝ) (h : a ≤ b) : (∫ y in a..b, fB y) ≤ 2 * Real.sqrt 3 := by
  have e : Real.exp (Real.log 3/2)^2 = 3 := (tsq _).trans (exp_log (by norm_num))
  have q : primitive (Real.log 3) = 2 * Real.sqrt 3 := by
    have t : Real.exp (Real.log 3/2) = Real.sqrt 3 := by
      exact (Real.sqrt_sq (exp_pos _).le).symm.trans (congrArg Real.sqrt e)
    rw [primitive,pow_succ,e,t]
    ring
  refine le_trans (cutoff (c:=Real.log 3) (F:=primitive) h (fun x => (fB_range x).1)
    ?_ fB_integrable (by unfold primitive; fun_prop) ?_ primitive_der) q.le
  · intro x hx
    have s : 3 ≤ Real.exp x := (exp_log (by norm_num : (0:ℝ)<3)).symm.le.trans
      (exp_le_exp.mpr hx)
    rw [fB,max_eq_left (by linarith),mul_zero]
  · intro x hx
    have s : Real.exp (x/2)^2 ≤ 3 := by
      rw [tsq]
      exact (exp_le_exp.mpr hx).trans_eq (exp_log (by norm_num))
    unfold primitive
    linarith only [mul_le_mul_of_nonneg_right s (exp_pos (x/2)).le,exp_pos (x/2)]

end
end Birrell.Stat
