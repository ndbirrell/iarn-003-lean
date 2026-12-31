module
public import Birrell.ExBase
public import Birrell.ExTiltParam
public import Birrell.ExTiltMeasure
public import Birrell.ExPhases

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Birrell.Decode
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Tilt

theorem mode {b c z : ℝ} (hz : 0 < z) (rel : b^2+c^2=z^2) :
    Mode (↑(b/z)) (↑(c/z)) b c z := by
  refine ⟨by simp,by simp,?_,?_,?_⟩
  · have h : (b/z)^2 + (c/z)^2 = 1 := by rw [div_pow,div_pow,← add_div,rel,div_self (by positivity)]
    exact_mod_cast h
  · have h : b*(b/z)+c*(c/z) = z := by field_simp; nlinarith
    exact_mod_cast h
  · have h : b*(c/z)-c*(b/z) = 0 := by ring
    exact_mod_cast h

theorem exclusion {e t : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) (l : -1/8 < t) (r : t < 1/8) :
    ∃ D, NullExclusion D ∧ matchLoss (letters4 (family e t)) D = tiltLoss e t := by
  let a := Real.sqrt (2*(1-e)-t)
  let b := Real.sqrt (1-e+t)
  let c := Real.sqrt e
  let d := Real.sqrt (2*e)
  let z := Real.sqrt (1+t)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hz : 0 < z := Real.sqrt_pos.mpr (by linarith)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have aa : a^2=2*(1-e)-t := Real.sq_sqrt (by linarith)
  have zz : z^2=1+t := Real.sq_sqrt (by linarith)
  have dd : d^2=2*e := Real.sq_sqrt (by linarith)
  have m := mode (b:=b) (c:=c) hz (by
    rw [zz,show b^2 = 1-e+t from Real.sq_sqrt (by linarith),
      show c^2 = e from Real.sq_sqrt lo];ring)
  obtain ⟨x,y,hx,hy,hn⟩ := phases ha hz hd (by nlinarith) (by nlinarith)
  refine ⟨_,complete wave m hx hy,?_⟩
  rw [family,exactLoss wave m,hn];rfl

end Tilt

/-- A differentiable family of prior-weighted columns with a fixed plane
and constant individual leakages. The tilted orbit has an explicit
three-outcome measurement at every sufficiently small real parameter. -/
theorem tilt_family {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    ∃ (A : ℝ → M 4 4) (P : M 4 4), IsStarProjection P ∧ P.rank = 2 ∧
    (∀ i j, DifferentiableAt ℝ (fun t => A t i j) 0) ∧
    A 0 * (A 0)ᴴ = Matrix.diagonal (fun i => (spec e 0 0 i : ℂ)) ∧
    (∀ j : Fin 3, overlap (A 0) 0 j.succ = (1-2*e)^2/3) ∧
    ∀ᶠ t in 𝓝 (0:ℝ), (∀ i, ((A t)ᴴ * A t) i i = 1/4) ∧
      (∀ i, (P * letters4 (A t) i).trace.re = 1-e) ∧
      ∃ D, NullExclusion D ∧ matchLoss (letters4 (A t)) D = tiltLoss e t := by
  obtain ⟨h,k⟩ := Tilt.at_origin lo hi
  refine ⟨Tilt.family e,Tilt.P,Tilt.plane.1,Tilt.plane.2,Tilt.smooth hi,h,k,?_⟩
  filter_upwards [Ioo_mem_nhds (show (-1/8:ℝ) < 0 by norm_num)
    (show (0:ℝ) < 1/8 by norm_num)] with t ht
  have p := Tilt.params lo hi ht.1 ht.2
  exact ⟨p.gram,p.cost,Tilt.exclusion lo hi ht.1 ht.2⟩

end
end Birrell.Decode
