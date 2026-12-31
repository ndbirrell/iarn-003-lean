module
public import Birrell.ExTiltMatrix
public import Birrell.ComparisonGame

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Birrell.Five
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open Decode.Tilt (P plane)

/-- A qubit with Bloch vector (x,y,z) supported in the first two coordinates. -/
def ray (x y z : ℝ) : M 4 4 :=
  !![⟨(1+x)/2,0⟩,⟨y/2,z/2⟩,0,0;
     ⟨y/2,-(z/2)⟩,⟨(1-x)/2,0⟩,0,0;
     0,0,0,0;
     0,0,0,0]

theorem ray_trace (x y z : ℝ) : (ray x y z).trace = 1 := by
  apply Complex.ext <;> norm_num [ray,trace,Fin.sum_univ_four]
  ring

theorem ray_plane (x y z : ℝ) : P * ray x y z = ray x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P,diagonal_mul,ray]

theorem ray_pair (x y z u v w : ℝ) :
    (ray x y z * ray u v w).trace.re = (1+x*u+y*v+z*w)/2 := by
  norm_num [trace,mul_apply,Fin.sum_univ_four,ray,Complex.mul_re]
  ring

theorem ray_proj {x y z : ℝ} (h : x^2 + y^2 + z^2 = 1) :
    IsStarProjection (ray x y z) := by
  constructor
  · change ray x y z * ray x y z = ray x y z
    ext i j
    apply Complex.ext
    all_goals fin_cases i <;> fin_cases j <;>
      norm_num [mul_apply,Fin.sum_univ_four,ray,Complex.mul_re,Complex.mul_im] <;>
      linarith only [h]
  · change (ray x y z)ᴴ = ray x y z
    ext i j
    apply Complex.ext
    all_goals fin_cases i <;> fin_cases j <;> norm_num [ray]

theorem proj_pos {A : M 4 4} (h : IsStarProjection A) : A.PosSemidef := by
  have t := posSemidef_conjTranspose_mul_self A
  rwa [show Aᴴ = A from h.isSelfAdjoint,show A * A = A from h.isIdempotentElem] at t

theorem complement_pair (x y z u v w : ℝ) :
    ((1-ray x y z) * ray u v w).trace.re = 1 - (1+x*u+y*v+z*w)/2 := by
  rw [sub_mul,one_mul,trace_sub,Complex.sub_re,ray_trace,Complex.one_re,ray_pair]

/-- Mean of the three planar trine states is maximally mixed on the plane. -/
theorem antipodes (r : ℝ) :
    ray (-1) 0 0 + ray (1/2) (-r/2) 0 + ray (1/2) (r/2) 0 = (3/2:ℂ) • P := by
  ext i j
  apply Complex.ext
  all_goals fin_cases i <;> fin_cases j <;>
    norm_num [P,ray,diagonal_apply] <;> ring

end
end Birrell.Five
