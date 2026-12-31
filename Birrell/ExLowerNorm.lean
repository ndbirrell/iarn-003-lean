module

public import Birrell.ExLowerProject

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Triple
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius
noncomputable section

local notation "Mat" => M 4 4

variable {D : Fin 4 → Mat} {m : Fin 4} {R : Mat}

def flashes (D : Fin 4 → Mat) (X : Mat) : Mat :=
  ∑ i, CFC.sqrt (D i) * X * axis i

theorem flashes_add (D : Fin 4 → Mat) (X Y : Mat) :
    flashes D (X+Y) = flashes D X + flashes D Y := by
  simp [flashes, Matrix.mul_add,Matrix.add_mul, Finset.sum_add_distrib]

theorem flashes_skip (D : Fin 4 → Mat) (X : Mat) (h : D m=0) :
    flashes D (X*(1-axis m)) = flashes D X := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : m=i
  · subst i; simp [h]
  simp only [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,axis_orth hi,sub_zero]

theorem flashes_sq (hd : NullExclusion D) (X : Mat) :
    (‖flashes D X‖ ^2 : ℂ) = ∑ i, (D i * (X*axis i*Xᴴ)).trace := by
  refine Eq.trans (Matrix.frobenius_norm_sq_eq_trace (flashes D X)) ?_
  rw [flashes,conjTranspose_sum,Finset.sum_mul,trace_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.mul_sum,Finset.sum_eq_single i]
  · rw [conjTranspose_mul,axis_star,← Matrix.mul_assoc,Matrix.mul_assoc _ (axis i) (axis i),
        axis_square,conjTranspose_mul,← Matrix.mul_assoc,trace_mul_comm,
        ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,sqrt_gram (hd.1 i)]
    simp only [Matrix.mul_assoc]
  · intro j _ hij
    rw [conjTranspose_mul,axis_star,← Matrix.mul_assoc,Matrix.mul_assoc _ (axis i),
      axis_orth (Ne.symm hij),Matrix.mul_zero,Matrix.zero_mul]
  · simp

theorem flashes_loss (hd : NullExclusion D) (A : Mat) :
    ‖flashes D ((2:ℂ) • A)‖ ^2 = matchLoss (letters4 A) D := by
  have h := congrArg Complex.re (flashes_sq hd ((2:ℂ) • A))
  rw [← Complex.ofReal_pow,Complex.ofReal_re,Complex.re_sum] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  have e : A*axis i*Aᴴ = colOuter A A i := by
    ext a b : 2
    rw [sandwich]
    rfl
  simp only [letters4,conjTranspose_smul, Matrix.smul_mul,Matrix.mul_smul,e,smul_smul]
  norm_num

theorem Mode.len (hr : Mode m R) (hd : NullExclusion D) (hmiss : D m = 0)
    (X : Mat) {l : ℝ} (hx : R * (Xᴴ*X) * R = (l:ℂ) • R) :
    ‖flashes D (X*R)‖ ^2 = l/3 := by
  have eq : (‖flashes D (X*R)‖ ^2 : ℂ) = (l:ℂ)/3 := by
    rw [flashes_sq hd]
    calc
      _ = ∑ i, (D i * ((1/3:ℂ) • (X*R*Xᴴ))).trace := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i=m
        · subst i; simp [hmiss]
        rw [conjTranspose_mul,hr.herm,← Matrix.mul_assoc _ R Xᴴ,
          Matrix.mul_assoc X R,Matrix.mul_assoc X (R * axis i),hr.pin h,
          Matrix.mul_smul,Matrix.smul_mul]
      _ = _ := by
        rw [← trace_sum,← Finset.sum_mul,hd.2.1,Matrix.one_mul,trace_smul,
           trace_mul_comm,← Matrix.mul_assoc]
        have t := congrArg Matrix.trace hx
        rw [trace_mul_comm,← Matrix.mul_assoc,hr.square,trace_mul_comm,trace_smul,hr.tr] at t
        rw [t,smul_eq_mul,smul_eq_mul]
        ring
  exact_mod_cast eq

end
end Birrell.Decode.Triple
