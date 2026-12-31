module

public import Birrell.MeasurementCompression

/-! A variational bound for a four-dimensional diagonal mean transported by
a contraction. The comparison projector lives in the original ambient space.
The diagonal weights of its compression are bounded by one and have sum
at most three, even when the compression is no longer a projector. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Cost for the mean state H and the specified ambient projector P. -/
def projectorCost (P H : Matrix ι ι ℂ) : ℝ := 1 - (P * H).trace.re

/-- The trace of a Hermitian contraction is bounded above by its rank. -/
theorem contraction_trace_le_rank {A : Matrix ι ι ℂ} (h : BinaryObservable A) :
    A.trace.re ≤ A.rank := by
  classical
  let e := h.1.eigenvalues
  have bound (i : ι) : e i ≤ 1 := by
    have hi := h.bounded h.1.eigenvectorUnitary i
    rw [spectral_diag h.1, Matrix.diagonal_apply_eq, Complex.ofReal_re] at hi
    exact (le_abs_self _).trans hi
  have tr : A.trace.re = ∑ i, e i := by
    rw [spectral_rep h.1, spectral_trace, Complex.ofReal_re]
  rw [tr, h.1.rank_eq_card_non_zero_eigs]
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => e i ≠ 0), e i := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by by_cases hi : e i = 0 <;> simp [hi]
    _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => e i ≠ 0), (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ => bound i)
    _ = _ := by simp [Fintype.card_subtype, e]

/-- The last index is the only one required to be minimal. -/
theorem four_weight_bound (d w : Ix → ℝ) (hd : 0 ≤ d (.inr 0))
    (hm : ∀ i, d (.inr 0) ≤ d i) (hs : ∑ i, d i = 1)
    (hw : ∀ i, w i ≤ 1) (ht : ∑ i, w i ≤ 3) :
    d (.inr 0) ≤ 1 - ∑ i, w i * d i := by
  have step : (∑ i, (1 - w i) * d (.inr 0)) ≤ ∑ i, (1 - w i) * d i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (sub_nonneg.mpr (hw i))
  rw [← Finset.sum_mul, Finset.sum_sub_distrib] at step
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, hs] at step
  have c : Fintype.card Ix = 4 := by simp [Ix]
  rw [c] at step
  push_cast at step
  nlinarith [mul_le_mul_of_nonneg_right ht hd]

/-- The four-coordinate density matrix in its chosen eigenbasis. -/
def diagonalMean (d : Ix → ℝ) : Op := Matrix.diagonal fun i => (d i : ℂ)

theorem projector_cost_bound {T : Matrix ι Ix ℂ} (ht : ‖T‖ ≤ 1)
    {d : Ix → ℝ} (hd : 0 ≤ d (.inr 0)) (hm : ∀ i, d (.inr 0) ≤ d i)
    (hs : ∑ i, d i = 1) {P : Matrix ι ι ℂ} (hp : IsStarProjection P) (hr : P.rank ≤ 3) :
    d (.inr 0) ≤ projectorCost P (T * diagonalMean d * Tᴴ) := by
  have obs : BinaryObservable P := ⟨hp.isSelfAdjoint,hp.norm_le⟩
  let B := Tᴴ * P * T
  have hb : BinaryObservable B := obs.compress ht
  have rank : B.rank ≤ 3 := (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hr)
  have tr : B.trace.re ≤ 3 := (contraction_trace_le_rank hb).trans (by exact_mod_cast rank)
  have diag (i : Ix) : (B i i).re ≤ 1 := (le_abs_self _).trans
    ((Complex.abs_re_le_norm _).trans ((Matrix.norm_apply_le_l2_opNorm B i i).trans hb.2))
  have bound := four_weight_bound d (fun i => (B i i).re) hd hm hs diag
    (by simpa only [Matrix.trace, diag_apply, Complex.re_sum] using tr)
  rw [projectorCost, compression_pairing]
  simpa only [diagonalMean, Matrix.trace, diag_apply, Matrix.mul_diagonal,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] using bound

end
end Birrell
