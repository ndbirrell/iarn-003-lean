module

public import Birrell.StatApprox
public import Birrell.StatTilt
public import Birrell.StatShape
public import Birrell.StatPowerBound

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory Filter
noncomputable section

variable {ι : Type} [Fintype ι] {r g : ι → ℝ} {N : ℕ} {α : ℝ}

def meanLog (r g : ι → ℝ) := ∑ i, r i * Real.log (g i)
def logVar (r g : ι → ℝ) := ∑ i, r i * (Real.log (g i) - meanLog r g)^2
def logScale (r g : ι → ℝ) (N : ℕ) := Real.sqrt N * Real.sqrt (logVar r g)
def deltaBE (r g : ι → ℝ) (N : ℕ) :=
  (∑ i, r i * |Real.log (g i) - meanLog r g|^3) /
    (2 * logVar r g * logScale r g N)

/-- The exact approximation input required from the i.i.d.
Berry--Esseen inequality. The path statistic is already shifted by ℓ. -/
def ApproxAt (r g : ι → ℝ) (α : ℝ) (N : ℕ) (Φ : ℝ → ℝ) :=
  CdfApprox (fun x : Fin N → ι => pathMass r x) (gap g α) Φ
    (N * meanLog r g - Real.log (1/α)) (logScale r g N) (deltaBE r g N)

def refined (r g : ι → ℝ) (α : ℝ) (N : ℕ) (area : ℝ) :=
  let q := tilt r g (1/2)
  markovScale r g α N *
    (area / (logScale q g N * Real.sqrt (2*Real.pi)) + 2*deltaBE q g N)

private theorem reduce_area [Nonempty ι] (hr : ∀ j, 0 ≤ r j) (one : ∑ j, r j = 1)
    (hg : ∀ j, 0 < g j) {Φ : ℝ → ℝ}
    (app : ApproxAt (tilt r g (1/2)) g α N Φ)
    {f : ℝ → ℝ} {area : ℝ}
    (hi : ∀ a b, IntervalIntegrable f volume a b)
    (fr : ∀ y, f y ∈ Set.Icc (0:ℝ) 1)
    (shape : ∀ a b y, a ≤ y → y ≤ b → min (f a) (f b) ≤ f y)
    (ha : ∀ a b, a ≤ b → (∫ y in a..b, f y) ≤ area) :
    (∑ x : Fin N → ι, markovScale r g α N *
      (pathMass (tilt r g (1/2)) x * f (gap g α x))) ≤ refined r g α N area := by
  rw [← Finset.mul_sum]
  have k : 0 < inverseMoment r g := half_moment r hg ▸ tilt_positive hr one g (1/2)
  have p : 0 ≤ markovScale r g α N :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg k.le _)
  exact mul_le_mul_of_nonneg_left (CdfApprox.average app
    (fun _ => Finset.prod_nonneg (fun _ _ => (tilt_law hr one g (1/2)).1 _)) hi fr shape ha) p

theorem endpoint_concentration [Nonempty ι] (hr : ∀ j, 0 ≤ r j) (one : ∑ j, r j = 1)
    (hg : ∀ j, 0 < g j) (ha : 0 < α) {Φ : ℝ → ℝ}
    (app : ApproxAt (tilt r g (1/2)) g α N Φ) :
    miss r g (1/α) N ≤ refined r g α N 2 := by
  classical
  refine le_trans ?_ (reduce_area hr one hg app fE_integrable fE_range fE_shape fE_area)
  unfold miss
  refine Finset.sum_le_sum fun x _ => ?_
  split
  next h =>
    have lt : ∏ i, g (x i) < 1/α := by
      simpa only [ite_eq_left (Fin.isLt _)] using h N le_rfl
    have neg : gap g α x < 0 := by
      rw [gap,← log_product hg,sub_neg]
      exact Real.log_lt_log (Finset.prod_pos fun _ _ => hg _) lt
    rw [fE,ite_eq_left neg]
    exact (half_likelihood hr one hg ha x).le
  next =>
    have k : 0 < inverseMoment r g := half_moment r hg ▸ tilt_positive hr one g (1/2)
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg k.le _))
      (mul_nonneg (Finset.prod_nonneg fun _ _ => (tilt_law hr one g (1/2)).1 _) (fE_range _).1)

theorem major_concentration [Nonempty ι] (hr : ∀ j, 0 ≤ r j) (one : ∑ j, r j = 1)
    (hg : ∀ j, 0 < g j) (ha : 0 < α) {Φ : ℝ → ℝ}
    (app : ApproxAt (tilt r g (1/2)) g α N Φ) :
    (∑ x : Fin N → ι, pathMass r x * major α (∏ i, g (x i))) ≤
      refined r g α N (2 * Real.sqrt 3) := by
  refine le_trans ?_ (reduce_area hr one hg app fB_integrable fB_range fB_shape fB_area)
  refine Finset.sum_le_sum fun x _ => le_of_eq ?_
  rw [half_likelihood hr one hg ha x, fB,exp_gap hg ha,major]
  ring

/-- The actual loss can be fractional. Only the hypothetical endpoint
law is tilted in this argument. -/
theorem PowerLaw.concentration {n : ℕ} {P : Plan n} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : ℕ → Ω → Fin (n+1)} {X : ℕ → Ω → ℝ} (h : PowerLaw μ P J X)
    (ha : 0 < α) {Φ : ℝ → ℝ}
    (app : ApproxAt (tilt (endpointMass P) (endpointG P) (1/2)) (endpointG P) α N Φ) :
    μ.real (survives P J X α N) ≤ refined (endpointMass P) (endpointG P) α N (2*Real.sqrt 3) :=
  (h.fractional ha N).trans (major_concentration (endpoint_nn h.valid h.target)
    (endpoint_sum h.valid) (endpoint_pos h.valid) ha app)

end
end Birrell.Stat
