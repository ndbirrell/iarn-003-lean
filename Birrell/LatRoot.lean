module

public import Birrell.LatOptimum

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {γ z : ℝ}

/-- A concrete two-sided estimate, uniform in ambient dimension. -/
theorem root_bounds (hd : 3 ≤ d) (hg : 0 < γ) (h : Best γ z)
    {x : ℝ} (hx : 0 ≤ x) (small : x ≤ 1/200) :
    let f := Phi (game d γ) 2
    f 0 + 4*γ*u z*Real.sqrt (x/3) - (1/2+8*γ)*x ≤ f x ∧
    f x ≤ f 0 + 4*γ*u z*Real.sqrt (x/3) + err γ z*x := by
  have h2 : 2 ≤ d := by omega
  obtain ⟨y,a,c⟩ := witness_floor hd hx small h.1 h.2.1 hg
  dsimp only
  rw [exact_value h2 hg h]
  exact ⟨c.trans (rank_lower h2 hx a),upper h2 hg h hx⟩

theorem root_error (hd : 3 ≤ d) (hg : 0 < γ) (h : Best γ z)
    {x : ℝ} (hx : 0 ≤ x) (small : x ≤ 1/200) :
    let f := Phi (game d γ) 2
    |f x - (f 0 + 4*γ*u z*Real.sqrt (x/3))| ≤ max (1/2+8*γ) (err γ z) * x := by
  obtain ⟨a,b⟩ := root_bounds hd hg h hx small
  apply abs_le.mpr
  exact ⟨by linarith only [a,mul_le_mul_of_nonneg_right (le_max_left (1/2+8*γ) (err γ z)) hx],
    by linarith only [b,mul_le_mul_of_nonneg_right (le_max_right (1/2+8*γ) (err γ z)) hx]⟩

/-- The infinite derivative is a right-hand statement for finite
positive penalties, with simultaneous budgets already mixed. -/
theorem infinite_slope (hd : 3 ≤ d) (hg : 0 < γ) (h : Best γ z) :
    let f := Phi (game d γ) 2
    Tendsto (fun x => (f x-f 0)/x) (𝓝[>] (0:ℝ)) atTop := by
  intro f
  have pos := (maximizer_stationary hg h.1 h.2.1 h.2.2).1
  have lim : Tendsto (fun x => Real.sqrt (x/3)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((show Continuous (fun x : ℝ => Real.sqrt (x/3)) by fun_prop).continuousAt
      (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  apply tendsto_atTop.2
  intro B
  let C := |B| + 1/2 + 8*γ
  have cp : 0 < 3*C := by unfold C; positivity
  have g : 0 < 4*γ*u z := by positivity
  filter_upwards [self_mem_nhdsWithin,lim.eventually (Iio_mem_nhds (div_pos g cp)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/200))] with x hx w sm
  have a : 0 < x := hx
  have l := (root_bounds hd hg h a.le (le_of_lt sm)).1
  have e : Real.sqrt (x/3)*(3*C) < 4*γ*u z := (lt_div_iff₀ cp).mp w
  have k : x*C ≤ 4*γ*u z*Real.sqrt (x/3) := by
    linarith only [mul_le_mul_of_nonneg_left e.le (Real.sqrt_nonneg (x/3)),
      congrArg (fun p => 3*C*p) (Real.sq_sqrt (by positivity : 0 ≤ x/3))]
  apply (le_div_iff₀ a).mpr
  unfold C at k
  unfold f
  linarith only [k,l,mul_le_mul_of_nonneg_right (le_abs_self B) a.le]

theorem strict_intercept (hd : 3 ≤ d) (hg : 0 < γ) {a b : ℝ} (line : PlaneLine d γ a b) :
    Phi (game d γ) 2 0 < a := by
  obtain ⟨z,h,_⟩ := unique_best hg
  have e := (infinite_slope hd hg h).eventually (eventually_gt_atTop b)
  obtain ⟨x,p,t,r⟩ := (e.and ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1 from mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds zero_lt_one)))).exists
  linarith only [(lt_div_iff₀ t).mp p,line x ⟨t.le,r.le⟩]

end
end Birrell.Lat
