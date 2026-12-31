module

public import Birrell.TenCompressAux

@[expose] public section
set_option autoImplicit false
namespace Birrell.Ten
open Matrix Monitor
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ}

/-- Compress the monitor into the common rank-d space and lift all
layers back to the physical space. The game state is never replaced
by its normalized compression. Both error estimates use one lottery. -/
theorem compressed_layers {R S ρ : M n n} {F σ : Fin D → M n n} {π : Fin D → ℝ}
    (dim : d = D+2) (hp : Prior π) (r : IsStarProjection R) (k : R.rank = d)
    (h : Detector S F σ) (state : Density ρ) :
    ∃ (w : Fin (D+1) → ℝ) (P : Fin (D+1) → M n n),
      (∀ t, 0 ≤ w t) ∧ (∑ t, w t) = 1 ∧
      (∀ t, IsStarProjection (P t) ∧ (P t).rank = 2+t.val) ∧
      (∑ t, w t * projectorCost (P t) ρ) ≤ projectorCost (R*S*R) ρ ∧
      (∑ t, w t * missed π t) ≤ auxError π (fun j => R*F j*R) σ := by
  obtain ⟨T,unit,range⟩ := compression_frame r k
  obtain ⟨τ,det,bound⟩ := complete_detector (by omega) hp r unit range h
  obtain ⟨V,s,he,ho,hb⟩ := sorted_effect det.1 (detector_complement det)
  have hd : D < d := by omega
  obtain ⟨w,hw,ht,hm,hle⟩ := layers hd V ho hb
  let Q := fun t : Fin (D+1) => leading V (d-D+t.val)
  refine ⟨w,fun t => T*Q t*Tᴴ,hw,ht,?_,?_,?_⟩
  · intro t
    obtain ⟨hQ,kQ⟩ : IsStarProjection (Q t) ∧ (Q t).rank=d-D+t.val :=
      leading_rank V (by omega)
    obtain ⟨p,q⟩ := lift_layer unit hQ
    exact ⟨p,q.trans (kQ.trans (by omega))⟩
  · have htr := pairing_nonneg hle (state.1.conjTranspose_mul_mul_same T)
    simp only [Matrix.sub_mul,trace_sub,Complex.sub_re,Matrix.sum_mul,trace_sum,
      Complex.re_sum,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at htr
    rw [← he] at htr
    simp only [compress_trace,compress_lift range] at htr
    simp only [projectorCost,Q,mul_sub,mul_one,Finset.sum_sub_distrib,ht]
    linarith only [htr]
  · apply le_trans _ ((aux_bound hd hp det he ho hb).trans bound)
    unfold missed
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply le_of_eq
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hm j,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split <;> simp [mul_comm]

end
end Birrell.Ten
