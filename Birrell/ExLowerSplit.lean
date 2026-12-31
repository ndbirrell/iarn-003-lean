module

public import Birrell.ExLowerProject

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Triple
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius
noncomputable section

local notation "Mat" => M 4 4

theorem mode_make {m : Fin 4} {R : Mat} (hh : Rᴴ = R) (hr : R*R=R)
    (hm : R*axis m = 0) (hu : ∀ i, i ≠ m → R i i = 1/3) : Mode m R := by
  refine ⟨hh,hr,hm,?_,hu⟩
  have t (i) : R i i = 1/3 - if i=m then 1/3 else 0 := by
    by_cases h : i=m
    · subst i
      rw [← diag_axis m R,trace_mul_comm,hm,trace_zero,ite_eq_left rfl,sub_self]
    rw [hu i h,ite_eq_right h,sub_zero]
  simp only [Matrix.trace,diag_apply,t,Finset.sum_sub_distrib]
  norm_num

/-- Three spectral modes of the occupied triple. -/
theorem split_modes (K : Mat) (kh : Kᴴ=K) (ks : K*K=1) (kd : ∀ i,K i i=0)
    (km : ∀ i j,i ≠ j → Complex.normSq (K i j)=1/3) (m : Fin 4) :
    ∃ U Q V : Mat, Mode m U ∧ Mode m Q ∧ Mode m V ∧
      U + Q + V = 1-axis m ∧
      ((1-axis m)*K*(1-axis m))*U = U ∧
      ((1-axis m)*K*(1-axis m))*Q = 0 ∧
      ((1-axis m)*K*(1-axis m))*V = -V := by
  let E := axis m
  let W := 1-E
  let B := W*K*W
  let Q := K*E*K
  let H := W-Q
  let U := (1/2:ℂ) • (H+B)
  let V := (1/2:ℂ) • (H-B)
  have eh : Eᴴ=E := axis_star m
  have ee : E*E=E := axis_square m
  have we : W*E=0 := by unfold W; rw [Matrix.sub_mul,Matrix.one_mul,ee,sub_self]
  have ww : W*W=W := by
    change W*(1-E)=W
    rw [Matrix.mul_sub,Matrix.mul_one,we,sub_zero]
  have wh : Wᴴ=W := by simp [W,eh]
  have qh : Qᴴ=Q := by simp [Q,eh,kh,Matrix.mul_assoc]
  have bh : Bᴴ=B := by simp [B,wh,kh,Matrix.mul_assoc]
  have hh : Hᴴ=H := by simp [H,wh,qh]
  have eke : E*K*E=0 := by unfold E;rw [axis_pin,kd,zero_smul]
  have eq : E*Q=0 := by unfold Q;rw [← Matrix.mul_assoc,← Matrix.mul_assoc,eke,Matrix.zero_mul]
  have qe : Q*E=0 := by unfold Q;rw [Matrix.mul_assoc K E,Matrix.mul_assoc K,eke,Matrix.mul_zero]
  have wq : W*Q=Q := by unfold W;rw [Matrix.sub_mul,Matrix.one_mul,eq,sub_zero]
  have qw : Q*W=Q := by unfold W;rw [Matrix.mul_sub,Matrix.mul_one,qe,sub_zero]
  have qq : Q*Q=Q := by
    unfold Q
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ K K,ks,Matrix.mul_one,
      Matrix.mul_assoc K E E,ee]
  have qm : Mode m Q := by
    refine mode_make qh qq qe ?_
    intro i hi
    have t : K m i = star (K i m) := by rw [← show Kᴴ m i = K m i by rw [kh]];rfl
    rw [show Q = K*axis m*K from rfl,sandwich,t]
    rw [show K i m * star (K i m) = (Complex.normSq (K i m):ℂ) from
      (Complex.mul_conj _),km i m hi]
    norm_num
  have bq : B*Q=0 := by
    unfold B
    rw [Matrix.mul_assoc _ W Q,wq,Matrix.mul_assoc W K Q,
      show K*Q=E*K by unfold Q; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ks,Matrix.one_mul],
      ← Matrix.mul_assoc,we,Matrix.zero_mul]
  have bw : B*W=B := by unfold B;rw [Matrix.mul_assoc,ww]
  have be : B*E=0 := by unfold B;rw [Matrix.mul_assoc,we,Matrix.mul_zero]
  have he : H*E=0 := by unfold H;rw [Matrix.sub_mul,we,qe,sub_zero]
  have bb : B*B=H := by
    have kk : K*W*K = 1-Q := by
      unfold W Q
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,ks]
    change B*(W*K*W) = W-Q
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,bw]
    unfold B
    rw [Matrix.mul_assoc W K,Matrix.mul_assoc W,kk,
      Matrix.mul_sub W 1 Q,Matrix.mul_one,wq,Matrix.sub_mul,ww,qw]
  have hb : H*B=B := by
    have r : B*H=B := by unfold H;rw [Matrix.mul_sub,bw,bq,sub_zero]
    rw [← bb,Matrix.mul_assoc,bb,r]
  have bh' : B*H=B := by unfold H;rw [Matrix.mul_sub,bw,bq,sub_zero]
  have hs : H*H=H := by rw [← bb,← Matrix.mul_assoc,bb,hb,bb]
  have dd (i) (h : i ≠ m) : H i i = 2/3 ∧ B i i = 0 := by
    constructor
    · rw [show H=W-Q from rfl,Matrix.sub_apply,qm.uniform i h]
      simp [W,E,axis,Matrix.single,Ne.symm h]
      norm_num
    · have eq1 : W*K*W = K-E*K-K*E := by
        unfold W
        rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,eke,sub_zero]
      simp [B,eq1,E,axis,Matrix.single,Matrix.mul_apply,Ne.symm h,kd]
  refine ⟨U,Q,V,?_,qm,?_,?_,?_,bq,?_⟩
  · apply mode_make
    · simp [U,hh,bh]
    · simp only [U,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,hs,bb,hb,bh']
      module
    · change U*E=0
      rw [show U=(1/2:ℂ) • (H+B) from rfl,Matrix.smul_mul,Matrix.add_mul,he,be,add_zero,smul_zero]
    · intro i hi
      simp [U,(dd i hi).1,(dd i hi).2]
      norm_num
  · apply mode_make
    · simp [V,hh,bh]
    · simp only [V,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,hs,bb,hb,bh']
      module
    · change V*E=0
      rw [show V=(1/2:ℂ) • (H-B) from rfl,Matrix.smul_mul,Matrix.sub_mul,he,be,sub_zero,smul_zero]
    · intro i hi
      simp [V,(dd i hi).1,(dd i hi).2]
      norm_num
  · change U + Q + V = W
    unfold U V H
    module
  · change B*U=U
    rw [show U=(1/2:ℂ) • (H+B) from rfl,Matrix.mul_smul,Matrix.mul_add,bh',bb,add_comm]
  · change B*V= -V
    rw [show V=(1/2:ℂ) • (H-B) from rfl,Matrix.mul_smul,Matrix.mul_sub,bh',bb]
    module

end
end Birrell.Decode.Triple
