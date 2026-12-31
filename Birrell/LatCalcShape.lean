module

public import Birrell.LatCalcSlope

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
noncomputable section


private theorem of_tangent (f g : ℝ → ℝ) (d : ℝ)
    (h : ∀ {a b : ℝ}, 0 ≤ a → a ≤ d → 0 ≤ b → b ≤ d → f b ≤ f a + g a*(b-a)) :
    ConcaveOn ℝ (Set.Icc 0 d) f := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb e
  have hz := (convex_Icc (𝕜:=ℝ) (0:ℝ) d) hx hy ha hb e
  let z := a*x+b*y
  change z ∈ Set.Icc 0 d at hz
  change a*f x+b*f y ≤ f z
  have k : a*x+b*y-(a+b)*z = 0 := by rw [e,one_mul];exact sub_self _
  have c : a*f z+b*f z = f z := by rw [← add_mul,e,one_mul]
  linarith only [mul_le_mul_of_nonneg_left (h hz.1 hz.2 hx.1 hx.2) ha,
    mul_le_mul_of_nonneg_left (h hz.1 hz.2 hy.1 hy.2) hb, c,congrArg (fun v => g z*v) k]

theorem win_concave : ConcaveOn ℝ (Set.Icc (0:ℝ) (1/3)) win :=
  of_tangent win winSlope (1/3) win_tangent

theorem lat_concave : ConcaveOn ℝ (Set.Icc 0 umax) lat :=
  of_tangent lat latSlope umax lat_tangent

theorem J_concave : ConcaveOn ℝ (Set.Icc 0 umax) J := by
  apply of_tangent J slope
  intro a b ha hb p q
  obtain ⟨r,s⟩ := lat_range p q
  have t := tangent ha hb r s
  rw [u_lat p q] at t
  exact t

theorem lat_strict : StrictMonoOn lat (Set.Icc 0 umax) := by
  intro a ha b hb h
  apply lt_of_le_of_ne (lat_increases ha.1 hb.2 h.le)
  intro e
  rw [← u_lat ha.1 ha.2,e,u_lat hb.1 hb.2] at h
  exact lt_irrefl _ h

theorem win_strict : StrictMonoOn win (Set.Icc (0:ℝ) (1/3)) := by
  intro a ha b hb h
  have x : sz a/3 < sz b/3 := by
    have y : 0 ≤ 1-3*b := by linarith [hb.2]
    have k : (1-3*b)^2 < (1-3*a)^2 := (sq_lt_sq₀ y (by linarith)).mpr (by linarith)
    unfold sz;linarith
  have z := Real.sqrt_lt_sqrt (sz_pos ha.1 ha.2).le x
  unfold win;linarith

theorem J_strict : StrictMonoOn J (Set.Icc 0 umax) :=
  fun _ ha _ hb h => win_strict (lat_range ha.1 ha.2) (lat_range hb.1 hb.2) (lat_strict ha hb h)

end
end Birrell.Lat
