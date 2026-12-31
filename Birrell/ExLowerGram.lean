module

public import Birrell.ExLowerProject

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Triple
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius
noncomputable section

local notation "Mat" => M 4 4

/-- Shift and normalize the two-pair Gram matrix to obtain a reflection. -/
theorem reflection {e : ℝ} {A : Mat} {V : unitary Mat}
    (hi : e < 1/2) (he : Aᴴ*A = spectralMat V (spec e 0 0)) (hn : ∀ i, (Aᴴ*A) i i=1/4)
    (pairs : ∀ i l, i ≠ l → overlap A i l = (1-2*e)^2/3) :
    ∃ K : Mat, Kᴴ=K ∧ K*K=1 ∧ (∀ i,K i i=0) ∧
      (∀ i j,i ≠ j → Complex.normSq (K i j)=1/3) ∧
      ((2:ℂ) • A)ᴴ * ((2:ℂ) • A) = 1 + ((1-2*e:ℝ):ℂ) • K := by
  let d := 1-2*e
  have dn : d ≠ 0 := by unfold d;linarith
  let s : Fin 4 → ℝ := ![1,1,-1,-1]
  let K := spectralMat V s
  have id : (4:ℂ) • (Aᴴ*A) = 1 + (d:ℂ) • K := by
    let mat (t : Fin 4 → ℝ) : Mat := Matrix.diagonal fun i => (t i : ℂ)
    have q : (4:ℂ) • mat (spec e 0 0) = 1 + (d:ℂ) • mat s := by
      ext i j : 2
      by_cases h : i=j
      · subst j; fin_cases i <;> simp [spec,mat,s,d] <;> ring
      · simp [mat,h]
    have x := congrArg (fun H : Mat => (V : Mat)*H*(V : Mat)ᴴ) q
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add, Matrix.add_mul,Matrix.mul_one,
      show (V : Mat)*(V : Mat)ᴴ=1 from V.property.2] at x
    rw [he]
    exact x
  refine ⟨K,(spectral_herm V s).eq,spectral_refl V (by intro i;fin_cases i <;> simp [s]),?_,?_,?_⟩
  · intro i
    have t := congrFun (congrFun id i) i
    simp only [Matrix.smul_apply,Matrix.add_apply,one_apply_eq,hn,smul_eq_mul] at t
    apply (mul_eq_zero.mp (show (d:ℂ) * K i i = 0 by linear_combination -t)).resolve_left
    exact_mod_cast dn
  · intro i j h
    have t := congrFun (congrFun id i) j
    simp only [Matrix.smul_apply,Matrix.add_apply,one_apply_ne h,zero_add,smul_eq_mul] at t
    have r := congrArg Complex.normSq t
    rw [map_mul,map_mul,Complex.normSq_ofReal] at r
    norm_num at r
    have p : 16 * Complex.normSq ((Aᴴ*A) i j) = d^2/3 := pairs i j h
    apply mul_left_cancel₀ (pow_ne_zero 2 dn)
    nlinarith [p]
  · simp only [conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    norm_num
    simpa [d] using id

theorem Mode.energy {R X K : Mat} {m : Fin 4} {d : ℝ}
    (hr : Mode m R) (hx : Xᴴ * X = 1 + (d:ℂ) • K)
    {t : ℝ} (ht : ((1-axis m)*K*(1-axis m))*R = (t:ℂ) • R) :
    R*(Xᴴ*X)*R = ((1+d*t:ℝ):ℂ) • R := by
  have a : R*(1-axis m) = R := by rw [Matrix.mul_sub,Matrix.mul_one,hr.miss,sub_zero]
  have b := congrArg Matrix.conjTranspose a
  simp only [conjTranspose_mul,conjTranspose_sub,conjTranspose_one,axis_star,hr.herm] at b
  have z : R*K*R = (t:ℂ) • R := by
    have w := congrArg (fun B => R*B) ht
    simp only [← Matrix.mul_assoc,a,Matrix.mul_smul,hr.square] at w
    rw [Matrix.mul_assoc _ (1-axis m) R,b] at w
    exact w
  rw [hx,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,hr.square,
    Matrix.smul_mul,z,smul_smul,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,
    add_smul,one_smul]

end
end Birrell.Decode.Triple
