module
public import Birrell.ExTiltMatrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Birrell.Decode
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Tilt

def v3 : ℂ := (↑(Real.sqrt 3) : ℂ) * Complex.I
def s3 : ℂ := ↑(Real.sqrt (1/3))

theorem wave : Wave v3 s3 := by
  constructor
  · simp [v3]
  · simp [s3]
  · rw [v3, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [s3, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num

def family (e t : ℝ) : M 4 4 :=
  X v3 s3 (Real.sqrt (1-e)) (Real.sqrt (2*(1-e)-t)) (Real.sqrt (1-e+t))
    (Real.sqrt e) (Real.sqrt (2*e))

theorem params {e t : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) (l : -1/8 < t) (r : t < 1/8) :
    Params v3 s3 (Real.sqrt (1-e)) (Real.sqrt (2*(1-e)-t)) (Real.sqrt (1-e+t))
      (Real.sqrt e) (Real.sqrt (2*e)) e t := by
  refine ⟨wave,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | exact Complex.conj_ofReal _ | (rw [← Complex.ofReal_pow,Real.sq_sqrt (by linarith)])
  all_goals push_cast
  all_goals rfl

theorem at_origin {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    family e 0 * (family e 0)ᴴ = Matrix.diagonal (fun i => (spec e 0 0 i : ℂ)) ∧
    ∀ j : Fin 3, overlap (family e 0) 0 j.succ = (1-2*e)^2/3 := by
  have h := params (t:=0) lo hi (by norm_num) (by norm_num)
  simp only [sub_zero,add_zero] at h
  simp only [family,sub_zero,add_zero]
  exact ⟨h.mean,h.pair⟩

theorem smooth {e : ℝ} (hi : e ≤ 1/2) (i j : Fin 4) :
    DifferentiableAt ℝ (fun t => family e t i j) 0 := by
  have df (f : ℝ → ℝ) (h : DifferentiableAt ℝ f 0) (n : f 0 ≠ 0) :
      DifferentiableAt ℝ (fun t => (Real.sqrt (f t) : ℂ)) 0 :=
    (Complex.ofRealCLM.differentiable _).comp 0 (h.sqrt n)
  have a := df (fun t => 2*(1-e)-t) (by fun_prop) (by dsimp; linarith)
  have b := df (fun t => 1-e+t) (by fun_prop) (by dsimp; linarith)
  fin_cases i <;> fin_cases j <;> simp [family,X] <;> fun_prop

end Tilt
end
end Birrell.Decode
