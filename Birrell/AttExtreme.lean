module

public import Birrell.AttFixed
public import Birrell.AttMean
public import Mathlib.Analysis.Convex.Extreme

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Att
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}

def slice (P : M d d) (t : ℝ) := {ρ : M d d | Density ρ ∧ 1-(P*ρ).trace.re = t}

private theorem real_scale (a : ℝ) (X : M d d) : a • X = (a:ℂ) • X := by
  ext i j : 2
  simp [Complex.real_smul]

theorem convex_slice (P : M d d) (t : ℝ) : Convex ℝ (slice P t) := by
  rintro x ⟨⟨px,tx⟩,hx⟩ y ⟨⟨py,ty⟩,hy⟩ a b ha hb hab
  rw [real_scale,real_scale b]
  refine ⟨⟨(px.smul (Complex.zero_le_real.mpr ha)).add (py.smul (Complex.zero_le_real.mpr hb)),
    ?_⟩,?_⟩
  · rw [trace_add,trace_smul,trace_smul,tx,ty,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
      ← Complex.ofReal_add,hab,Complex.ofReal_one]
  · rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul,
      smul_eq_mul,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.mul_re,Complex.ofReal_im,
      Complex.ofReal_im,Complex.ofReal_re,Complex.ofReal_re]
    linarith [congrArg (fun z => a*z) hx,congrArg (fun z => b*z) hy,
      congrArg (fun z => z*t) hab]

/-- The fixed-leakage slice is the actual finite convex hull of its pure states. -/
theorem slice_hull {P : M d d} (hp : IsStarProjection P) (t : ℝ) :
    slice P t = convexHull ℝ {ρ | ρ ∈ slice P t ∧ Lat.Ray ρ} := by
  refine Set.Subset.antisymm ?_ (convexHull_min (fun _ h => h.1) (convex_slice P t))
  rintro ρ ⟨hρ,ht⟩
  obtain ⟨α,f,w,A,hw,hs,ha,mix,fix⟩ := fixed_refinement (ρ:=fun _ => ρ) (fun _ => hρ) hp
  have eq : ρ = ∑ x, w x • letters (A x) 0 := by
    have h := congrArg (fun B : M d d => (4:ℂ) • B) (mix 0)
    simp only [withPrior,smul_smul,Finset.smul_sum] at h
    norm_num at h
    simpa only [real_scale,letters,smul_smul,mul_comm (4:ℂ)] using h
  rw [eq]
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hs
  intro i _
  apply subset_convexHull
  have h : Lat.Ray (letters (A i) 0) := Lat.rays_valid (ha i) 0
  exact ⟨⟨h.1,by rw [letters,fix];exact ht⟩,h⟩

theorem extreme_pure {P ρ : M d d} {t : ℝ} (hp : IsStarProjection P)
    (h : ρ ∈ (slice P t).extremePoints ℝ) : Lat.Ray ρ := by
  rw [slice_hull hp t] at h
  exact (extremePoints_convexHull_subset h).2

end
end Birrell.Decode.Att
