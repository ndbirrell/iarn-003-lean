module

public import Birrell.CalDynVelocity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "op" => Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=ι)

variable {T s h : ℝ}

/-- Uniform control of a nonnegative square root. The regularization
removes the singularity at times of zero exterior population. -/
private theorem regularized {f v : ℝ → ℝ} (ht : 0 ≤ T)
    (c : ContinuousOn f (Set.Icc 0 T)) (p : ∀ x, 0 ≤ f x)
    (d : ∀ x ∈ Set.Ioo 0 T, ∃ y, HasDerivAt f (2*y) x ∧ |y| ≤ Real.sqrt (f x)*v x)
    (nv : ∀ x, 0 ≤ v x) (iv : IntervalIntegrable v volume 0 T) :
    Real.sqrt (f T) ≤ Real.sqrt (f 0) + ∫ t in (0:ℝ)..T, v t := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  let F := fun t => Real.sqrt (f t + ε^2)
  have k (x : ℝ) : Real.sqrt (f x) ≤ F x :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have b (x : ℝ) (hx : x ∈ Set.Ioo 0 T) : HasDerivAt F (deriv F x) x ∧ |deriv F x| ≤ v x := by
    obtain ⟨y,a,u⟩ := d x hx
    have q : 0 < f x+ε^2 := add_pos_of_nonneg_of_pos (p x) (by positivity)
    have z : HasDerivAt F (2*y/(2*F x)) x := (a.add_const (ε^2)).sqrt q.ne'
    refine ⟨z.differentiableAt.hasDerivAt,?_⟩
    have r : 0 < F x := Real.sqrt_pos.mpr q
    have pv : 0 ≤ v x := nv x
    rw [z.deriv,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by positivity : 0 < 2*F x)]
    apply (div_le_iff₀ (by positivity : 0 < 2*F x)).mpr
    linarith only [u,mul_le_mul_of_nonneg_right (k x) pv]
  have iF : IntervalIntegrable (deriv F) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht] at iv ⊢
    refine iv.mono' (measurable_deriv F).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t t'
    exact (Real.norm_eq_abs _).le.trans (b t t').2
  have cont : ContinuousOn F (Set.Icc 0 T) := (c.add continuousOn_const).sqrt
  have u := intervalIntegral.integral_mono_on_of_le_Ioo ht iF iv
    (fun x hx => (le_abs_self _).trans (b x hx).2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht cont
    (fun x hx => (b x hx).1) iF] at u
  have st : F 0 ≤ Real.sqrt (f 0) + ε := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt (p 0), Real.sqrt_nonneg (f 0)]
  linarith only [k T,u,st]

theorem exterior_amplitude {R : Matrix ι ι ℂ} {H : ℝ → Matrix ι ι ℂ} {ψ : ℝ → EuclideanSpace ℂ ι}
    (r : IsStarProjection R) (ht : 0 ≤ T)
    (c : ContinuousOn ψ (Set.Icc 0 T))
    (hH : ∀ t ∈ Set.Ioo 0 T, (H t).IsHermitian)
    (evol : ∀ t ∈ Set.Ioo 0 T, HasDerivAt ψ ((-Complex.I) • op (H t) (ψ t)) t)
    (normed : ∀ t ∈ Set.Icc 0 T, ‖ψ t‖ = 1)
    (start : ‖op (1-R) (ψ 0)‖ ≤ s)
    (hi : IntervalIntegrable (fun t => ‖(1-R)*H t*R‖) volume 0 T)
    (cap : (∫ t in (0:ℝ)..T, ‖(1-R)*H t*R‖) ≤ h) :
    ‖op (1-R) (ψ T)‖ ≤ s+h := by
  have q := regularized (v:=fun t => ‖(1-R)*H t*R‖) (f:=fun t => ‖op (1-R) (ψ t)‖^2) ht
    (((op (1-R)).continuous.comp_continuousOn c).norm.pow 2)
    (fun _ => sq_nonneg _) (fun t ht' => by
      rw [Real.sqrt_sq (norm_nonneg _)]
      exact exterior_speed r (hH t ht') (evol t ht') (normed t (Set.Ioo_subset_Icc_self ht')))
    (fun _ => norm_nonneg _) hi
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at q
  exact q.trans (add_le_add start cap)

end
end Birrell.Cal
