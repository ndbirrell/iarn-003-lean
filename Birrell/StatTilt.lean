module

public import Birrell.CalPlan
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory Filter
noncomputable section

variable {ι : Type} [Fintype ι] {r g : ι → ℝ} {N : ℕ}

def logSum (g : ι → ℝ) (x : Fin N → ι) := ∑ i, Real.log (g (x i))

omit [Fintype ι] in
theorem log_product (hg : ∀ j, 0 < g j) (x : Fin N → ι) :
    Real.log (∏ i, g (x i)) = logSum g x :=
  Real.log_prod (fun _ _ => (hg _).ne')

def tiltK (r g : ι → ℝ) (τ : ℝ) := ∑ j, r j * Real.exp (-τ * Real.log (g j))

def tilt (r g : ι → ℝ) (τ : ℝ) (j : ι) :=
  r j * Real.exp (-τ * Real.log (g j)) / tiltK r g τ

theorem tilt_positive (hr : ∀ j, 0 ≤ r j) (one : ∑ j, r j = 1)
    (g : ι → ℝ) (τ : ℝ) : 0 < tiltK r g τ := by
  apply Finset.sum_pos'
  · exact fun j _ => mul_nonneg (hr j) (Real.exp_pos _).le
  have e : ∃ j, 0 < r j := by
    by_contra! h
    have n := Finset.sum_nonpos (s:=Finset.univ) (fun j _ => h j)
    linarith
  obtain ⟨j,p⟩ := e
  exact ⟨j,Finset.mem_univ _,mul_pos p (Real.exp_pos _)⟩

theorem tilt_law (hr : ∀ j, 0 ≤ r j) (one : ∑ j, r j = 1) (g : ι → ℝ) (τ : ℝ) :
    (∀ j, 0 ≤ tilt r g τ j) ∧ (∑ j, tilt r g τ j) = 1 := by
  have k := tilt_positive hr one g τ
  refine ⟨fun j => div_nonneg (mul_nonneg (hr j) (Real.exp_pos _).le) k.le,?_⟩
  unfold tilt
  rw [← Finset.sum_div]
  exact div_self k.ne'

/-- Path likelihood identity. It also covers zero-mass categories. -/
theorem likelihood (hr : ∀ j, 0 ≤ r j) (one : ∑ j, r j = 1)
    (g : ι → ℝ) (τ : ℝ) (x : Fin N → ι) :
    pathMass (tilt r g τ) x * (tiltK r g τ ^ N * Real.exp (τ * logSum g x)) =
      pathMass r x := by
  have k := tilt_positive hr one g τ
  unfold pathMass tilt
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← Real.exp_sum,← Finset.mul_sum]
  change (_ * Real.exp (-τ * logSum g x) / _) * _ = _
  rw [neg_mul,Real.exp_neg]
  field_simp [k.ne']

open scoped Classical in
/-- The simulation weights are unbiased for first passage, with zero
assigned at any crossing, including a crossing precisely at the horizon. -/
theorem estimator_mean (hr : ∀ j, 0 ≤ r j) (one : ∑ j, r j = 1)
    (g : ι → ℝ) (τ H : ℝ) (N : ℕ) :
    (∑ x : Fin N → ι, pathMass (tilt r g τ) x *
      (if NoCross g H x then tiltK r g τ ^ N * Real.exp (τ * logSum g x) else 0)) =
      miss r g H N := by
  unfold miss
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_ite,likelihood hr one,mul_zero]

theorem half_moment (r : ι → ℝ) (hg : ∀ j, 0 < g j) :
    tiltK r g (1/2) = inverseMoment r g := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show -(1/2:ℝ) * Real.log (g i) = -(Real.log (g i)/2) by ring,
    Real.exp_neg,Real.exp_half,Real.exp_log (hg i)]

def gap (g : ι → ℝ) (α : ℝ) (x : Fin N → ι) := logSum g x - Real.log (1/α)

def markovScale (r g : ι → ℝ) (α : ℝ) (N : ℕ) :=
  Real.sqrt (1/α) * (inverseMoment r g)^N

omit [Fintype ι] in
theorem exp_gap (hg : ∀ j, 0 < g j) {α : ℝ} (ha : 0 < α) (x : Fin N → ι) :
    Real.exp (gap g α x) = α*(∏ i, g (x i)) := by
  rw [gap,← log_product hg,Real.exp_sub,Real.exp_log (Finset.prod_pos fun _ _ => hg _),
    Real.exp_log (by positivity)]
  field_simp

theorem half_likelihood (hr : ∀ j, 0 ≤ r j) (one : ∑ j, r j = 1)
    (hg : ∀ j, 0 < g j) {α : ℝ} (ha : 0 < α) (x : Fin N → ι) :
    pathMass r x = markovScale r g α N * (pathMass (tilt r g (1/2)) x *
      Real.exp (gap g α x / 2)) := by
  rw [← likelihood hr one g (1/2) x,half_moment r hg,markovScale,
    show Real.sqrt (1/α) = Real.exp (Real.log (1/α)/2) by
      rw [Real.exp_half,Real.exp_log (by positivity)]]
  have e : Real.exp (1 / 2 * logSum g x) =
      Real.exp (Real.log (1/α)/2) * Real.exp (gap g α x / 2) := by
    rw [← Real.exp_add,gap]
    congr 1
    ring
  rw [e]
  ring

/-- A block up to ceil(h/zmax) cannot skip a crossing. -/
theorem safe_block {h z : ℝ} (hz : 0 < z) {k L : ℕ}
    (cap : L ≤ ⌈h/z⌉₊) (early : k < L)
    (inc : ℕ → ℝ) (bound : ∀ i < k, inc i ≤ z) :
    ∑ i ∈ Finset.range k, inc i < h := by
  have u := (Nat.lt_ceil.mp (early.trans_le cap))
  have s := Finset.sum_le_sum (s:=Finset.range k)
    (fun i hi => bound i (Finset.mem_range.mp hi))
  exact s.trans_lt (by simpa using (lt_div_iff₀ hz).mp u)

end
end Birrell.Stat
