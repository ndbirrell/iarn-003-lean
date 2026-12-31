module

public import Birrell.DecodePlane

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

def Shape (q : ℝ) (P : Mat) (A : Matrix ι (Fin 4) ℂ) : Prop :=
  (∀ i, (Aᴴ * P * A) i i = ((1-q:ℝ):ℂ)/4) ∧
  ∀ i l, i ≠ l →
    16 * Complex.normSq ((Aᴴ*A) i l) = (1-2*q)^2/3 ∧
    16 * Complex.normSq ((Aᴴ*P*A) i l) = (1-q)^2/3

omit [DecidableEq ι] in
theorem geometry {q : ℝ} (ho : Ordered q 0 0) (lt : q < 1/2)
    {V : unitary (M 4 4)} {T A : Matrix ι (Fin 4) ℂ}
    (he : T * frame V (spec q 0 0) = A) (hf : Tᴴ*A = frame V (spec q 0 0))
    (ha : WeightedFour A)
    (hp : ∀ i l, i ≠ l → 16 * Complex.normSq ((Aᴴ*A) i l) = (1-2*q)^2/3) :
    A*Aᴴ*(T*J*Tᴴ) = (((1-q)/2:ℝ):ℂ) • (T*J*Tᴴ) ∧ Shape q (T*J*Tᴴ) A := by
  let s := spec q 0 0
  let X := frame V s
  let D : M 4 4 := Matrix.diagonal fun i => (s i : ℂ)
  have xx : X*Xᴴ=D := frame_mean V ho.nn
  have f : Aᴴ*T=Xᴴ := by rw [← show Tᴴ*A=X from hf,conjTranspose_mul,conjTranspose_conjTranspose]
  have d : D*J = (((1-q)/2:ℝ):ℂ) • J := by
    rw [show D = Matrix.diagonal fun i => (s i : ℂ) from rfl,J,diagonal_mul_diagonal,← diagonal_smul]
    congr 1
    funext i
    fin_cases i <;> simp [s,spec]
  constructor
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc A,f,
      show A*Xᴴ=T*D by rw [← he,Matrix.mul_assoc,← xx],
      Matrix.mul_assoc T,d,Matrix.mul_smul,Matrix.smul_mul]
  have g : Aᴴ*A=Xᴴ*X := by
    calc
      _ = Aᴴ*(T*X) := by rw [show T*X=A from he]
      _ = _ := by rw [← Matrix.mul_assoc,f]
  have p : Aᴴ*(T*J*Tᴴ)*A = Xᴴ*J*X := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,f,Matrix.mul_assoc _ Tᴴ,hf]
  have id : ((1-2*q:ℝ):ℂ) • (Aᴴ*(T*J*Tᴴ)*A) =
      ((1-q:ℝ):ℂ) • (Aᴴ*A - ((q/2:ℝ):ℂ) • (1:M 4 4)) := by
    rw [p,g]
    have mid : ((1-2*q:ℝ):ℂ) • (scaled s * J * scaled s) =
        ((1-q:ℝ):ℂ) • (D - ((q/2:ℝ):ℂ) • (1:M 4 4)) := by
      have eq : scaled s * J = J * scaled s := by
        rw [scaled,J,diagonal_mul_diagonal,diagonal_mul_diagonal]
        simp [mul_comm]
      rw [eq,Matrix.mul_assoc,scaled_sq ho.nn]
      change ((1-2*q:ℝ):ℂ) • (J*D) = _
      have jd : J*D=D*J := by simp [D,J,diagonal_mul_diagonal,mul_comm]
      rw [jd,d]
      ext i k : 2
      by_cases h : i=k
      · subst k
        fin_cases i <;> simp [J,D,s,spec] <;> ring
      · simp [D,J,h]
    have z := congrArg (fun H : M 4 4 => (V : M 4 4)*H*(V : M 4 4)ᴴ) mid
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
      show (V : M 4 4)*(V : M 4 4)ᴴ=1 from V.property.2] at z
    rw [show Xᴴ*X = spectralMat V s from frame_gram V ho.nn]
    simpa only [X,frame,conjTranspose_mul,scaled_herm,conjTranspose_conjTranspose,
      spectralMat,D,Matrix.mul_assoc] using z
  have nz : ((1-2*q:ℝ):ℂ) ≠ 0 := by exact_mod_cast (show 1-2*q ≠ 0 by linarith)
  constructor
  · intro i
    apply mul_left_cancel₀ nz
    have z := congrFun (congrFun id i) i
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,diag_weighted.mp ha,one_apply_eq] at z
    rw [z]; push_cast; ring
  · intro i l h
    refine ⟨hp i l h,?_⟩
    have z := congrFun (congrFun id i) l
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,one_apply_ne h,mul_zero,sub_zero] at z
    have n := congrArg Complex.normSq z
    simp only [map_mul,Complex.normSq_ofReal] at n
    apply mul_left_cancel₀ (show (1-2*q)^2 ≠ 0 by exact pow_ne_zero _ (by linarith))
    linear_combination 16*n + (1-q)^2*(hp i l h)

end
end Birrell.Decode
