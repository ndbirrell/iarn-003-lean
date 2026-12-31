module

public import Birrell.LatData
public import Birrell.Parseval
public import Birrell.PriceDomain

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


variable {d : ℕ}
local notation "Mat" => M d d
variable {ρ σ : Fin 4 → M d d} {P : M d d} {t : Fin 4 → ℝ} {q r : ℝ}

private theorem flip (A B : Mat) : hs B A = hs A B := by
  unfold hs
  rw [← Complex.conj_re (Aᴴ * B).trace, ← Complex.star_def,
    ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

private theorem center (A B : Mat) :
    sqF (A-B) = sqF A - 2*hs A B + sqF B := by
  have w : (Bᴴ*A).trace.re = (Aᴴ*B).trace.re := flip _ _
  simp only [sqF,hs,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    trace_sub,Complex.sub_re,w]
  ring

private theorem projections (h : Projected ρ P σ t q) :
    sqF P = 2 ∧ (∀ i, sqF (σ i) = 1) ∧ (∀ i, hs P (σ i) = 1) := by
  refine ⟨?_,fun i => ?_,fun i => ?_⟩
  · rw [sqF,hs,show Pᴴ = P from h.plane.isSelfAdjoint,
      show P*P=P from h.plane.isIdempotentElem,projection_rank_trace h.plane,h.rank]
    norm_num
  · rw [sqF,hs,(h.normed i).1.isHermitian.eq,h.pureS,(h.normed i).2,Complex.one_re]
  · rw [hs,show Pᴴ=P from h.plane.isSelfAdjoint,h.inside,(h.normed i).2,Complex.one_re]

private theorem innerAvg (A : Mat) (s : Fin 4 → Mat) :
    hs A (avg s) = (∑ i, hs A (s i))/4 := by
  simp only [hs,avg,Matrix.mul_smul,Matrix.mul_sum,trace_smul,smul_eq_mul,trace_sum,
    Complex.mul_re,Complex.re_sum]
  norm_num
  ring

private theorem innerTint (A : Mat) : hs A (avg (tint t σ)) =
    (∑ i, t i * hs A (σ i))/4 := by
  rw [innerAvg]
  simp only [hs,tint,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private theorem innerOne (h : Projected ρ P σ t q) :
    hs P (avg σ) = 1 := by
  rw [innerAvg]
  norm_num [(projections h).2.2]

theorem radius (h : Projected ρ P σ t q) : ∃ r : ℝ, 0 ≤ r ∧ 2*sqF (avg σ) = 1+r^2 := by
  have a := frob_cs P (avg σ)
  rw [innerOne h,(projections h).1] at a
  refine ⟨Real.sqrt (2*sqF (avg σ)-1), Real.sqrt_nonneg _,?_⟩
  rw [Real.sq_sqrt (by linarith)]
  ring

private theorem overlap_cap (h : Projected ρ P σ t q) (hr : 0 ≤ r)
    (rs : 2*sqF (avg σ) = 1+r^2) (i : Fin 4) :
    hs (avg σ) (σ i) ≤ (1+r)/2 := by
  let B := (((1:ℝ)/2:ℝ):ℂ) • P
  have e : sqF B = 1/2 := by
    unfold B
    rw [sqF_scale,(projections h).1]
    norm_num
  have df (A : Mat) : hs B A = hs P A / 2 := by
    unfold B
    rw [flip,flip A P,hs,hs,Matrix.mul_smul,trace_smul,smul_eq_mul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have f (A : Mat) : hs A B = hs P A / 2 := (flip B A).trans (df A)
  have s : hs (avg σ-B) (σ i-B) =
      hs (avg σ) (σ i) - hs (avg σ) B - hs B (σ i) + sqF B := by
    simp only [sqF,hs,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re]
    ring
  obtain ⟨_,b,c⟩ := projections h
  have j := frob_cs (avg σ-B) (σ i-B)
  rw [s,center,center,e,f,f,df,innerOne h,b,c,show sqF (avg σ) = (1+r^2)/2 by linarith] at j
  nlinarith

/-- Subtracting the weighted mean of the normalized projections costs at most
(1+r)q in squared mean, with a quadratic improvement from the trace. -/
theorem compressed_mean (h : Projected ρ P σ t q) (hr : 0 ≤ r)
    (rs : 2*sqF (avg σ) = 1+r^2) :
    2*sqF (avg σ) - 2*(1+r)*q + q^2 ≤ 2*sqF (avg σ - avg (tint t σ)) ∧
    (1-q)^2 ≤ 2*sqF (avg σ - avg (tint t σ)) := by
  have tq : hs P (avg (tint t σ)) = q := by
    rw [innerTint];simp [(projections h).2.2,h.cost]
  have k := frob_cs P (avg (tint t σ))
  rw [tq,(projections h).1] at k
  have z : hs (avg σ) (avg (tint t σ)) ≤ q*(1+r)/2 := by
    rw [innerTint]
    have e := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (overlap_cap h hr rs i) (h.tn i)
    rw [← Finset.sum_mul,h.cost] at e
    linarith
  constructor
  · rw [center]
    linarith
  · have e : hs P (avg σ - avg (tint t σ)) = hs P (avg σ) - hs P (avg (tint t σ)) := by
      rw [hs,hs,hs,Matrix.mul_sub,trace_sub,Complex.sub_re]
    have u := frob_cs P (avg σ - avg (tint t σ))
    rw [e,innerOne h,tq,(projections h).1] at u
    exact u

end
end Birrell.Lat
