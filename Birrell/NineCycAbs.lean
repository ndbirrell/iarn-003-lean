module

public import Birrell.NineDefs

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Matrix Lat.Trine
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
local notation "Mat" => M 3 3
local notation "Ket" => Fin 3 → ℂ
set_option maxHeartbeats 850000


private theorem norm_of_split {X Y : Mat} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (h : Y*X=0) (t : (X-Y).trace=0) : traceNorm ((1/4:ℂ) • (X-Y)) = X.trace.re / 2 := by
  have k : X*Y = 0 := by
    simpa [hx.isHermitian.eq,hy.isHermitian.eq] using congrArg Matrix.conjTranspose h
  have ps : 0 ≤ (1/4:ℂ) • (X+Y) := ((hx.add hy).smul (by simp : (0:ℂ) ≤ 1/4)).nonneg
  have a : CFC.abs ((1/4:ℂ) • (X-Y)) = (1/4:ℂ) • (X+Y) := by
    rw [CFC.abs,CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) ps]
    change _ = ((1/4:ℂ) • (X-Y))ᴴ * _
    simp [hx.isHermitian.eq,hy.isHermitian.eq,
      Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,h,k]
  rw [trace_sub,sub_eq_zero] at t
  rw [traceNorm,a,trace_smul,trace_add,← t]
  norm_num [smul_eq_mul,Complex.mul_re]
  ring

variable {D : Mat} {x w : Ket} {t s : ℝ}

/-- The resolvent gives an exact dual certificate by a congruence. -/
private theorem residual {K : Mat} (hk : K.PosSemidef) (r : K *ᵥ x = w)
    (p : star x ⬝ᵥ w = 1/2) : (K - (outer w + outer w)).PosSemidef := by
  let V := vecMulVec x (star w)
  have a : K * V = outer w := by rw [show V = _ from rfl, mul_vecMulVec,r];rfl
  have b : Vᴴ * K = outer w := by
    simpa [hk.isHermitian.eq,outer] using congrArg Matrix.conjTranspose a
  have c : Vᴴ * outer w = (1/2:ℂ) • outer w := by
    rw [show V = vecMulVec x (star w) from rfl,conjTranspose_vecMulVec,star_star,outer,
      vecMulVec_mul_vecMulVec,p,vecMulVec_smul]
  have q := hk.conjTranspose_mul_mul_same (1-(V+V))
  rw [Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_add,a,
    conjTranspose_sub,conjTranspose_add,conjTranspose_one,Matrix.sub_mul,Matrix.one_mul,
    Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,b,c] at q
  rw [show (1/2:ℂ) • outer w + (1/2:ℂ) • outer w = outer w by
    rw [← add_smul,show (1/2:ℂ)+1/2=1 by norm_num,one_smul],sub_self,add_zero,sub_zero] at q
  exact q

/-- A rank-one perturbation of a negative diagonal with the resolvent
equation has positive part supported on the resolvent vector. -/
theorem cyclic_norm (hd : D.PosSemidef) (hs : 0 < s) (ht : 0 < t)
    (r : (D+t • (1:Mat)) *ᵥ x = w) (p : star x ⬝ᵥ w = 1/2)
    (p' : star w ⬝ᵥ x = 1/2) (xs : star x ⬝ᵥ x = s)
    (tr : (outer w + outer w - D).trace = 0) :
    traceNorm ((1/4:ℂ) • (outer w + outer w - D)) = t/2 := by
  let X := (↑(t/s):ℂ) • outer x
  have hx : X.PosSemidef := (outer_pos x).smul (Complex.zero_le_real.mpr (by positivity))
  have a : X.trace.re = t := by
    rw [show X = (↑(t/s):ℂ) • outer x from rfl,trace_smul,outer,trace_vecMulVec,
      dotProduct_comm,xs,smul_eq_mul,← Complex.ofReal_mul,div_mul_cancel₀ t hs.ne',
      Complex.ofReal_re]
  have q : X *ᵥ x = t • x := by
    rw [show X = (↑(t/s):ℂ) • outer x from rfl,outer,smul_mulVec,vecMulVec_mulVec,xs]
    ext i
    simp [mul_left_comm,mul_comm]
    field_simp
    exact Or.inl trivial
  let K := D + X
  have k : K *ᵥ x = w := by
    rw [add_mulVec,smul_mulVec,one_mulVec] at r
    rw [show K = D+X from rfl,add_mulVec,q,r]
  let Y := K - (outer w + outer w)
  have hy : Y.PosSemidef := residual (hd.add hx) k p
  have u : Y * X = 0 := by
    unfold Y X
    rw [Matrix.mul_smul,Matrix.sub_mul,Matrix.add_mul (outer w)]
    unfold outer
    rw [mul_vecMulVec K,k,vecMulVec_mul_vecMulVec,p',vecMulVec_smul,
      ← add_smul,show (1/2:ℂ)+1/2=1 by norm_num,one_smul,sub_self,smul_zero]
  have e : X - Y = outer w + outer w - D := by unfold Y K; abel
  rw [← e,norm_of_split hx hy u (by rw [e,tr]),a]

end
end Birrell.Nine
