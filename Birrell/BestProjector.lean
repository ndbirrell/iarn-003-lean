module

public import Birrell.ProjectorCost
public import Birrell.ProjectorExtension

/-! Sharpness of the ambient projector comparison. Extend the three
retained directions to a rank-three projector even when some are zero. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- All three leading contributions survive. Any extra contribution
from the fourth coordinate is nonnegative. -/
theorem retaining_three {T : Matrix ι Ix ℂ} {d : Ix → ℝ}
    (hd : 0 ≤ d (.inr 0)) (hs : ∑ i, d i = 1)
    (iso : Tᴴ * T * diagonalMean d = diagonalMean d)
    {P : Matrix ι ι ℂ} (hp : IsStarProjection P)
    (keep : P * T.submatrix id Sum.inl = T.submatrix id Sum.inl) :
    projectorCost P (T * diagonalMean d * Tᴴ) ≤ d (.inr 0) := by
  have fix (k : ι) (a : Fin 3) : (P * T) k (.inl a) = T k (.inl a) :=
    congrArg (fun B : Matrix ι (Fin 3) ℂ => B k a) keep
  let B := Tᴴ * P * T
  have main (a : Fin 3) : (B (.inl a) (.inl a)).re * d (.inl a) = d (.inl a) := by
    have e : B (.inl a) (.inl a) = (Tᴴ * T) (.inl a) (.inl a) := by
      unfold B
      rw [Matrix.mul_assoc]
      conv_lhs => rw [Matrix.mul_apply]
      conv_rhs => rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [fix]
    rw [e]
    have v := congrArg (fun D : Op => (D (.inl a) (.inl a)).re) iso
    simpa [diagonalMean, Complex.mul_re] using v
  have ps : P.PosSemidef := by
    have p := posSemidef_conjTranspose_mul_self P
    rw [show Pᴴ = P from hp.isSelfAdjoint, show P * P = P from hp.isIdempotentElem] at p
    exact p
  have z : 0 ≤ B (.inr 0) (.inr 0) := (ps.conjTranspose_mul_mul_same T).diag_nonneg
  have e : (B * diagonalMean d).trace.re = ∑ i, (B i i).re * d i := by
    simp [Matrix.trace, diagonalMean, Complex.re_sum, Complex.mul_re]
  rw [projectorCost, compression_pairing, e, Fintype.sum_sum_type, Fin.sum_univ_one]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one] at hs
  simp_rw [main]
  linarith [mul_nonneg (Complex.nonneg_iff.mp z).1 hd]

/-- The minimum among ambient rank-three projectors is attained.
For dimension below three, the lower bound alone still applies. -/
theorem minimum_three {T : Matrix ι Ix ℂ} (ht : ‖T‖ ≤ 1)
    {d : Ix → ℝ} (hd : 0 ≤ d (.inr 0)) (hm : ∀ i, d (.inr 0) ≤ d i)
    (hs : ∑ i, d i = 1) (iso : Tᴴ * T * diagonalMean d = diagonalMean d)
    (hc : 3 ≤ Fintype.card ι) :
    ∃ P : Matrix ι ι ℂ, IsStarProjection P ∧ P.rank = 3 ∧
      P * T.submatrix id Sum.inl = T.submatrix id Sum.inl ∧
      projectorCost P (T * diagonalMean d * Tᴴ) = d (.inr 0) := by
  obtain ⟨P,hh,sq,rank,keep⟩ := extend_three (T.submatrix id Sum.inl) hc
  have hp : IsStarProjection P := ⟨sq,hh⟩
  exact ⟨P,hp,rank,keep,le_antisymm (retaining_three hd hs iso hp keep)
    (projector_cost_bound ht hd hm hs hp rank.le)⟩

end
end Birrell
