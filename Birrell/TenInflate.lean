module

public import Birrell.LatResults

/-! Inflation of one monitor error on compressing a noncommuting effect. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Ten
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {R E ρ : M n n} {η : ℝ}

private theorem frob_sub (A B : M n n) :
    sqF (A-B) ≤ (Real.sqrt (sqF A)+Real.sqrt (sqF B))^2 := by
  have c (X Y : M n n) : -(Real.sqrt (sqF X)*Real.sqrt (sqF Y)) ≤ hs X Y := by
    have s : 0 ≤ Real.sqrt (sqF X)*Real.sqrt (sqF Y) := by positivity
    have e : (Real.sqrt (sqF X)*Real.sqrt (sqF Y))^2 = sqF X * sqF Y := by
      rw [mul_pow,Real.sq_sqrt (sqF_nonneg X),Real.sq_sqrt (sqF_nonneg Y)]
    nlinarith only [s,e,Lat.frob_cs X Y]
  have m : sqF (A-B) = sqF A - hs A B - (hs B A - sqF B) := by
    rw [sqF,hs,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
      trace_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re]
    rfl
  rw [m,add_sq,Real.sq_sqrt (sqF_nonneg _),Real.sq_sqrt (sqF_nonneg _)]
  linarith only [c A B,c B A]

private theorem frob_compression {Q H : M n n} (q : IsStarProjection Q) (h : H.PosSemidef)
    (state : Density ρ) :
    sqF (CFC.sqrt H * Q * CFC.sqrt ρ) = (Q*H*Q*ρ).trace.re := by
  have a : (CFC.sqrt H).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have b : (CFC.sqrt ρ).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have eq : (CFC.sqrt H * Q)ᴴ * (CFC.sqrt H * Q) = Q*H*Q := by
    rw [conjTranspose_mul,a.isHermitian.eq,show Qᴴ=Q from q.isSelfAdjoint,
      ← Matrix.mul_assoc,Matrix.mul_assoc Q,CFC.sqrt_mul_sqrt_self _ h.nonneg]
  rw [sqF,hs,conjTranspose_mul,b.isHermitian.eq,← Matrix.mul_assoc,
    Matrix.mul_assoc (CFC.sqrt ρ),eq,trace_mul_cycle,CFC.sqrt_mul_sqrt_self _ state.1.nonneg,
    trace_mul_comm]

theorem inflate_eq (hr : IsStarProjection R) (hc : (1-E).PosSemidef) (state : Density ρ) :
    projectorCost (R*E*R) ρ = projectorCost R ρ + sqF (CFC.sqrt (1-E)*R*CFC.sqrt ρ) := by
  rw [frob_compression hr hc state,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    show R*R=R from hr.isIdempotentElem,Matrix.sub_mul,trace_sub,Complex.sub_re]
  unfold projectorCost
  ring

theorem inflate_sqrt (hr : IsStarProjection R) (he : E.PosSemidef) (hc : (1-E).PosSemidef)
    (state : Density ρ) :
    projectorCost (R*E*R) ρ ≤ projectorCost R ρ +
      (Real.sqrt (projectorCost E ρ) + Real.sqrt (projectorCost R ρ))^2 := by
  let Q := 1-R
  have q : IsStarProjection Q := hr.one_sub
  let f := fun X => CFC.sqrt (1-E)*X*CFC.sqrt ρ
  have eq : f R = f 1 - f Q := by
    unfold f Q
    rw [Matrix.mul_sub,Matrix.sub_mul,sub_sub_cancel]
  have p : sqF (f 1) = projectorCost E ρ := by
    unfold f
    rw [frob_compression (.one _) hc state,Matrix.one_mul,Matrix.mul_one,
      Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,state.2]
    rfl
  have r : sqF (f Q) ≤ projectorCost R ρ := by
    have k := he.mul_mul_conjTranspose_same Q
    rw [show Qᴴ=Q from q.isSelfAdjoint] at k
    have u : (Q*ρ).trace.re = projectorCost R ρ := by
      unfold Q
      rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,state.2]
      rfl
    unfold f
    rw [frob_compression q hc state,Matrix.mul_sub Q 1 E,Matrix.mul_one,Matrix.sub_mul,
      show Q*Q=Q from q.isIdempotentElem,Matrix.sub_mul,trace_sub,Complex.sub_re,u]
    exact sub_le_self _ (pairing_nonneg k state.1)
  rw [inflate_eq hr hc state]
  apply add_le_add le_rfl
  change sqF (f R) ≤ _
  rw [eq]
  refine (frob_sub _ _).trans ?_
  rw [p]
  exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Real.sqrt_le_sqrt r)) 2

private theorem young {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hη : 0 < η) :
    y + (Real.sqrt x + Real.sqrt y)^2 ≤ (1+η)*x + (2+1/η)*y := by
  have r := sq_nonneg (η * Real.sqrt x - Real.sqrt y)
  rw [sub_sq,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy] at r
  rw [add_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
  field_simp
  linarith only [r]

/-- Equation (inflate) in Proposition 10. No commutation between the
effect, the confinement projector and the input state is required. -/
theorem inflate (hr : IsStarProjection R) (he : E.PosSemidef) (hc : (1-E).PosSemidef)
    (state : Density ρ) (hη : 0 < η) :
    projectorCost (R*E*R) ρ ≤ (1+η)*projectorCost E ρ + (2+1/η)*projectorCost R ρ := by
  have c (F : M n n) (h : (1-F).PosSemidef) : 0 ≤ projectorCost F ρ := by
    have k := pairing_nonneg h state.1
    rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,state.2] at k
    exact k
  exact (inflate_sqrt hr he hc state).trans
    (young (c E hc) (c R (Lat.star_pos hr.one_sub)) hη)

end
end Birrell.Ten
