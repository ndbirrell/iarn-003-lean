module

public import Birrell.TenCompressFrame

@[expose] public section
set_option autoImplicit false
namespace Birrell.Ten
open Matrix Monitor
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ}

variable {T : M n d} {R S : M n n} {F σ : Fin D → M n n} {π : Fin D → ℝ}

/-- Complete the compressed substate to a density by putting all
missing mass on a fixed axis. Every compressed identification
probability can only improve under this replacement. -/
theorem complete_substate (hd : 0 < d) (r : IsStarProjection R) (range : T*Tᴴ=R)
    {B : M n n} (hb : Density B) :
    ∃ τ : M d d, Density τ ∧ (τ - Tᴴ*B*T).PosSemidef := by
  let C := Tᴴ*B*T
  have pos : C.PosSemidef := hb.1.conjTranspose_mul_mul_same T
  have le : 0 ≤ 1 - C.trace := by
    refine Complex.nonneg_iff.mpr ⟨?_,?_⟩
    · have e := pairing_nonneg (Lat.star_pos r.one_sub) hb.1
      rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,hb.2] at e
      rwa [show C = Tᴴ*B*T by rfl,trace_mul_cycle,range]
    · simp [(Complex.nonneg_iff.mp pos.trace_nonneg).2]
  let Y := axis (1 : unitary (M d d)) ⟨0,hd⟩
  have hY : Density Y := axis_density _ _
  have e := hY.1.smul le
  refine ⟨C+(1-C.trace) • Y,⟨pos.add e,?_⟩,?_⟩
  · rw [trace_add,trace_smul,hY.2,smul_eq_mul,mul_one]
    abel
  · rwa [show Tᴴ*B*T=C by rfl,add_sub_cancel_left]

/-- Only the monitor and auxiliary states are moved to the smaller
space. All failures not accounted for by pass and identification
remain valid failures after compression. -/
theorem complete_detector (hd : 0 < d) (hp : Prior π) (r : IsStarProjection R)
    (unit : Tᴴ*T=1) (range : T*Tᴴ=R) (h : Detector S F σ) :
    ∃ τ : Fin D → M d d,
      Detector (Tᴴ*S*T) (fun j => Tᴴ*F j*T) τ ∧
      auxError π (fun j => Tᴴ*F j*T) τ ≤ auxError π (fun j => R*F j*R) σ := by
  choose τ hτ ps using fun j => complete_substate hd r range (h.2.2.2 j)
  have pf j := (h.2.1 j).conjTranspose_mul_mul_same T
  refine ⟨τ,⟨h.1.conjTranspose_mul_mul_same T,pf,?_,hτ⟩,?_⟩
  · have q := h.2.2.1.conjTranspose_mul_mul_same T
    simpa only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_sum,Matrix.sum_mul,
      unit] using q
  · apply sub_le_sub_left
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp.1 j).le
    have a := pairing_nonneg (pf j) (ps j)
    rw [Matrix.mul_sub,trace_sub,Complex.sub_re,compress_trace,compress_lift range] at a
    exact sub_nonneg.mp a

end
end Birrell.Ten
