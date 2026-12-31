module

public import Birrell.MonitorMaxima
public import Mathlib.Analysis.Convex.Slope

@[expose] public section
set_option autoImplicit false
namespace Birrell.Eight
open Monitor
noncomputable section

/-- Mix the optimal pairs at two budgets. Their actual costs may be smaller
than the budgets, and the same inequalities hold after mixing. -/
theorem phi_concave {d k : ℕ} (G : Game d) (lo : 0 < k) (hi : k ≤ d) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (Phi G k) := by
  refine ⟨convex_Icc 0 1,?_⟩
  intro x hx y hy a b ha hb h
  obtain ⟨u,hu,hux⟩ := (rank_maximum G lo hi hx.1).1
  obtain ⟨v,hv,hvy⟩ := (rank_maximum G lo hi hy.1).1
  have mix := (convex_convexHull ℝ (singleRank G k)) hu hv ha hb h
  have hn : 0 ≤ a*x+b*y := add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  apply (rank_maximum G lo hi hn).2
  exact ⟨a*u+b*v,mix,add_le_add (mul_le_mul_of_nonneg_left hux ha)
    (mul_le_mul_of_nonneg_left hvy hb)⟩

/-- At an interior budget, the supremum of the right secant slopes exists
and is at most every left secant slope. This gives a global supporting line
without any differentiability requirement. -/
theorem concave_support {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) f)
    {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    ∃ b : ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ f y + b*(x-y) := by
  let S := {s : ℝ | ∃ z ∈ Set.Icc (0:ℝ) 1, y < z ∧ s = (f z-f y)/(z-y)}
  have ne : S.Nonempty := ⟨_,1,⟨zero_le_one,le_rfl⟩,hy1,rfl⟩
  have ub (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hxy : x < y) :
      (f y-f x)/(y-x) ∈ upperBounds S := by
    rintro s ⟨z,hz,hyz,rfl⟩
    exact hf.slope_anti_adjacent hx hz hxy hyz
  have bd : BddAbove S := ⟨_,ub 0 ⟨le_rfl,zero_le_one⟩ hy⟩
  refine ⟨sSup S,?_⟩
  intro x hx
  rcases lt_trichotomy x y with h | rfl | h
  · have hs := (le_div_iff₀ (sub_pos.mpr h)).mp (csSup_le ne (ub x hx h))
    linarith only [hs]
  · simp
  · have hs := (div_le_iff₀ (sub_pos.mpr h)).mp
      (le_csSup bd (show (f x-f y)/(x-y) ∈ S from ⟨x,hx,h,rfl⟩))
    linarith only [hs]

theorem support_exists {d k : ℕ} (G : Game d) (lo : 0 < k) (hi : k ≤ d)
    {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    ∃ b : ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1, Phi G k x ≤ Phi G k y + b*(x-y) :=
  concave_support (phi_concave G lo hi) hy hy1

end
end Birrell.Eight
