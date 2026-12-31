module

public import Birrell.DecodeTransport

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

def J : M 4 4 := Matrix.diagonal ![1,1,0,0]

theorem diag_le {B : Mat} (hb : BinaryObservable B) (i : ι) : (B i i).re ≤ 1 :=
  (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    ((Matrix.norm_apply_le_l2_opNorm B i i).trans hb.2))

theorem trJ (B : M 4 4) :
    (B*J).trace.re = (B 0 0).re + (B 1 1).re := by
  simp [J,Matrix.trace,Fin.sum_univ_succ]

variable {P : Matrix ι ι ℂ} {T : Matrix ι (Fin 4) ℂ}

theorem plane_eq (ht : ‖T‖ ≤ 1) (hp : IsStarProjection P) (hr : P.rank ≤ 2)
    (h : (P*(T*J*Tᴴ)).trace.re = 2) : P = T*J*Tᴴ := by
  have hj : IsStarProjection J := by
    constructor
    · change J*J=J
      rw [J,diagonal_mul_diagonal]
      congr 1
      funext i
      fin_cases i <;> simp
    · change Jᴴ=J
      simp [J]
      intro i
      fin_cases i <;> simp
  let Q := T*J*Tᴴ
  have hq : BinaryObservable Q := by
    have h0 : BinaryObservable J := ⟨hj.isSelfAdjoint,hj.norm_le⟩
    simpa only [conjTranspose_conjTranspose] using
      h0.compress (T := Tᴴ) (by rw [Matrix.l2_opNorm_conjTranspose]; exact ht)
  have b : (Q*Q).trace.re ≤ 2 := by
    change (Q*(T*J*Tᴴ)).trace.re ≤ 2
    rw [compression_pairing,trJ]
    linarith [diag_le (hq.compress ht) 0,diag_le (hq.compress ht) 1]
  have r : P.trace.re ≤ 2 := (contraction_trace_le_rank
    (show BinaryObservable P from ⟨hp.isSelfAdjoint,hp.norm_le⟩)).trans (by exact_mod_cast hr)
  apply sub_eq_zero.mp
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  obtain ⟨lo,im⟩ := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (P-Q)).trace_nonneg
  refine Complex.ext ?_ im.symm
  apply le_antisymm _ lo
  change ((P-Q)ᴴ*(P-Q)).trace.re ≤ 0
  rw [conjTranspose_sub,show Pᴴ=P from hp.isSelfAdjoint,hq.1.eq,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,show P*P=P from hp.isIdempotentElem,
    trace_sub,trace_sub,trace_sub,trace_mul_comm Q P]
  change (P*Q).trace.re = 2 at h
  simp only [Complex.sub_re]
  linarith

theorem plane_bound {q a b : ℝ} (ho : Ordered q a b)
    (ht : ‖T‖ ≤ 1) (hp : IsStarProjection P) (hr : P.rank ≤ 2)
    {A : Matrix ι (Fin 4) ℂ} {V : unitary (M 4 4)}
    (he : T * frame V (spec q a b) = A) :
    q ≤ projectorCost P (A*Aᴴ) ∧
    (q < 1/2 → a=0 → b=0 → projectorCost P (A*Aᴴ) = q → P = T*J*Tᴴ) := by
  let B := Tᴴ*P*T
  let w := fun i => (B i i).re
  have obs : BinaryObservable P := ⟨hp.isSelfAdjoint,hp.norm_le⟩
  have hb : BinaryObservable B := obs.compress ht
  have rank : B.rank ≤ 2 := (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hr)
  have tr : B.trace.re ≤ 2 := (contraction_trace_le_rank hb).trans (by exact_mod_cast rank)
  have r : w 0 + w 1 + w 2 + w 3 ≤ 2 := by
    simpa [Matrix.trace,Fin.sum_univ_succ,w,add_assoc] using tr
  have up (i) : w i ≤ 1 := diag_le hb i
  have lo (i) : 0 ≤ w i := by
    have ps := posSemidef_conjTranspose_mul_self P
    rw [show Pᴴ=P from hp.isSelfAdjoint,show P*P=P from hp.isIdempotentElem] at ps
    exact (Complex.nonneg_iff.mp ((ps.conjTranspose_mul_mul_same T).diag_nonneg (i := i))).1
  have c : projectorCost P (A*Aᴴ) = 1 -
      (w 0*((1-q+a)/2) + w 1*((1-q-a)/2) + w 2*((q+b)/2) + w 3*((q-b)/2)) := by
    rw [← he,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc T _ (frame _ _)ᴴ,
      frame_mean V ho.nn,projectorCost,compression_pairing]
    simp [Matrix.trace,spec,Fin.sum_univ_succ,w,B,add_assoc]
  rw [c]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (up 0)) ho.a0,
      mul_nonneg (show 0 ≤ 2-(w 0+w 1+w 2+w 3) by linarith) (show 0 ≤ (1-q-a)/2 from ho.nn 1),
      mul_nonneg (lo 2) (show 0 ≤ 1-2*q-a-b by linarith [ho.ab]),
      mul_nonneg (lo 3) (show 0 ≤ 1-2*q-a+b by linarith [ho.ab,ho.b0])]
  · intro lt ha hb' eq
    subst a b
    apply plane_eq ht hp hr
    rw [compression_pairing,trJ]
    change w 0 + w 1 = 2
    by_contra h
    have l : w 0 + w 1 < 2 := lt_of_le_of_ne (by linarith [up 0,up 1]) h
    nlinarith [mul_pos (sub_pos.mpr l) (show 0 < 1-2*q by linarith),
      mul_le_mul_of_nonneg_right r ho.q0]

end
end Birrell.Decode
