module

public import Birrell.LatResults

@[expose] public section
set_option autoImplicit false
namespace Birrell.Ten
open Matrix Monitor
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ}

/-- An orthonormal coordinate map from the intended space into the
physical space, with image exactly the range of the common projector. -/
theorem compression_frame {R : M n n} (r : IsStarProjection R) (k : R.rank = d) :
    ∃ T : M n d, Tᴴ*T = 1 ∧ T*Tᴴ = R := by
  obtain ⟨V,h⟩ := sorted_projector r
  rw [k] at h
  have he := R.rank_le_card_width
  rw [k,Fintype.card_fin] at he
  let i : Fin d → Fin n := Fin.castLE he
  let J : M n d := (1 : M n n).submatrix id i
  have a : Jᴴ*J = 1 := by
    ext j l
    simp [J,Matrix.mul_apply,Matrix.one_apply,i]
  have b : J*Jᴴ = Matrix.diagonal (fun l => (if l.val < d then (1:ℂ) else 0)) := by
    ext l m
    rw [Matrix.mul_apply,diagonal_apply]
    by_cases hl : l.val < d
    · let j : Fin d := ⟨l.val,hl⟩
      have eq : i j = l := rfl
      rw [Finset.sum_eq_single j]
      · simp [J,Matrix.one_apply,eq,hl,eq_comm]
      · intro t _ ne
        have u : l ≠ i t := fun e => ne (Fin.ext (congrArg (@Fin.val n) e.symm))
        simp [J,Matrix.one_apply,u]
      · simp
    · refine (Finset.sum_eq_zero (fun t _ => ?_)).trans ?_
      · have u : l ≠ i t := fun e => hl (e.symm ▸ t.isLt)
        simp [J,Matrix.one_apply,u]
      · simp [hl]
  refine ⟨(V : M n n)*J,?_,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (V : M n n)ᴴ,
      show (V : M n n)ᴴ*V=1 from V.property.1,Matrix.one_mul,a]
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (V : M n n),b,h,leading,spectralMat]
    simp [apply_ite Complex.ofReal]

/-- A lifted layer is an orthogonal projector of the original rank. -/
theorem lift_layer {T : M n d} (unit : Tᴴ*T=1) {P : M d d} (hp : IsStarProjection P) :
    IsStarProjection (T*P*Tᴴ) ∧ (T*P*Tᴴ).rank = P.rank := by
  have pp : IsStarProjection (T*P*Tᴴ) := by
    constructor
    · change (T*P*Tᴴ)*(T*P*Tᴴ) = _
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (T*P) Tᴴ T,
        unit,Matrix.mul_one,Matrix.mul_assoc T P P,show P*P=P from hp.isIdempotentElem]
    · change (T*P*Tᴴ)ᴴ = _
      rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
        show Pᴴ=P from hp.isSelfAdjoint,Matrix.mul_assoc]
  refine ⟨pp,?_⟩
  have t := projection_rank_trace pp
  rw [trace_mul_comm,← Matrix.mul_assoc,unit,Matrix.one_mul,projection_rank_trace hp] at t
  exact_mod_cast t.symm

/-- Evaluation in compressed coordinates preserves the trace pairing. -/
theorem compress_trace {T : M n d} (X : M d d) (σ : M n n) :
    (X*(Tᴴ*σ*T)).trace = (T*X*Tᴴ*σ).trace := by
  simpa using compression_pairing X Tᴴ σ

theorem compress_lift {T : M n d} {R : M n n} (range : T*Tᴴ=R) (X : M n n) :
    T*(Tᴴ*X*T)*Tᴴ=R*X*R := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,range,Matrix.mul_assoc (R*X),range]

end
end Birrell.Ten
