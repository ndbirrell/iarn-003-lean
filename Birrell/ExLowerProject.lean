module

public import Birrell.DecodeTheorem

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Triple
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius
noncomputable section

local notation "Mat" => M 4 4

def axis (i : Fin 4) : Mat := Matrix.single i i 1

@[simp] theorem axis_star (i : Fin 4) : (axis i)ᴴ = axis i := by simp [axis]

@[simp] theorem axis_square (i : Fin 4) : axis i * axis i = axis i := by
  ext a b : 2
  simp [axis,Matrix.single,Matrix.mul_apply,ite_and]
  split_ifs <;> rfl

theorem axis_orth {i j : Fin 4} (h : i ≠ j) : axis i * axis j = 0 := by
  ext a b : 2
  simp [axis,Matrix.single,Matrix.mul_apply,ite_and,h]

theorem sandwich (i : Fin 4) (X Y : Mat) (a b : Fin 4) :
    (X * axis i * Y) a b = X a i * Y i b := by
  simp [axis,Matrix.single,Matrix.mul_apply,ite_and]

theorem axis_pin (i : Fin 4) (X : Mat) :
    axis i * X * axis i = X i i • axis i := by
  ext a b : 2
  by_cases h : i=a <;> by_cases h' : i=b <;>
    simp [axis,Matrix.single,Matrix.mul_apply,ite_and,h,h']

theorem diag_axis (i : Fin 4) (X : Mat) : (axis i * X).trace = X i i := by
  rw [axis,trace_single_mul,one_smul]

structure Mode (m : Fin 4) (R : Mat) : Prop where
  herm : Rᴴ=R
  square : R*R=R
  miss : R*axis m=0
  tr : R.trace=1
  uniform : ∀ i, i ≠ m → R i i = 1/3

theorem Mode.pin {m i : Fin 4} {R : Mat} (hr : Mode m R) (hi : i ≠ m) :
    R*axis i*R = (1/3:ℂ) • R := by
  let B := R*axis i*R
  have h1 : Bᴴ=B := by
    rw [show B = R*axis i*R from rfl,conjTranspose_mul,conjTranspose_mul,hr.herm,
      axis_star,Matrix.mul_assoc]
  have left : R*B=B := by
    unfold B
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hr.square]
  have right : B*R=B := by unfold B; rw [Matrix.mul_assoc,hr.square]
  have tr : B.trace=1/3 := by
    unfold B
    rw [trace_mul_comm,← Matrix.mul_assoc,hr.square,trace_mul_comm,diag_axis,hr.uniform i hi]
  have sq : B*B = (1/3:ℂ) • B := by
    calc
      _ = B*R*axis i*R := by simp only [B,Matrix.mul_assoc]
      _ = _ := by
        rw [right]
        unfold B
        rw [Matrix.mul_assoc R (axis i) R,Matrix.mul_assoc R (axis i * R) (axis i),
          axis_pin,hr.uniform i hi,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  change B = _
  apply sub_eq_zero.mp
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  simp only [conjTranspose_sub,h1,conjTranspose_smul,hr.herm,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,sq,left,right,hr.square,
    trace_sub,trace_smul,tr,hr.tr,smul_eq_mul]
  norm_num

end
end Birrell.Decode.Triple
