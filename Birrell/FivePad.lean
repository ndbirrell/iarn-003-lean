module

public import Birrell.ComparisonFit
public import Birrell.ComparisonLift
public import Birrell.PriceDomain

/-! Padding four-state games for the uniform auxiliary bound. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Five
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- Extend an arbitrary feasible four-dimensional strategy. The orthogonal
complement is sent to a label different from the omitted label, so the
same omitted effect remains zero even when the ambient dimension grows. -/
theorem pad_game {d k : ℕ} (hd : 4 ≤ d) {ρ : Fin 4 → M 4 4} {P : M 4 4}
    {E F : Fin 3 → M 4 4} {L : Fin 4 → M 4 4} (hρ : ∀ i, Density (ρ i))
    (hp : IsStarProjection P) (hr : P.rank=k) (he : ∀ j, BinaryEffects (E j) (F j))
    (hl : NullExclusion L) :
    ∃ (σ : Fin 4 → M d d) (Q : M d d) (A B : Fin 3 → M d d) (R : Fin 4 → M d d),
      (∀ i, Density (σ i)) ∧ IsStarProjection Q ∧ Q.rank = k ∧
      (∀ j, BinaryEffects (A j) (B j)) ∧ NullExclusion R ∧
      paperCost Q σ = paperCost P ρ ∧ matchLoss σ R = matchLoss ρ L ∧
      paperSuccess σ A B = paperSuccess ρ E F := by
  obtain ⟨J,hj⟩ := embed_four (ι := Fin d) (by simpa using hd)
  have tr (X : M 4 4) : (padded J X).trace = X.trace := by
    rw [padded,trace_mul_comm,← Matrix.mul_assoc,hj,Matrix.one_mul]
  have pp : IsStarProjection (padded J P) := by
    constructor
    · change (J * P * Jᴴ) * (J * P * Jᴴ) = _
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.mul_assoc (J * P) Jᴴ J,
        hj,Matrix.mul_one,Matrix.mul_assoc J P P,show P*P=P from hp.isIdempotentElem]
      rfl
    · change (padded J P)ᴴ = _
      rw [padded,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
        show Pᴴ=P from hp.isSelfAdjoint,Matrix.mul_assoc]
  have rp : (padded J P).rank = k := by
    have t := projection_rank_trace pp
    rw [tr,projection_rank_trace hp,hr] at t
    exact_mod_cast t.symm
  let T := 1 - J * Jᴴ
  have extra (X : M 4 4) : pulled J (padded J X + T) = X := by
    unfold T
    rw [pulled,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc Jᴴ J Jᴴ,hj, Matrix.one_mul,sub_self,Matrix.zero_mul,add_zero]
    exact pull_pad hj _
  let A := fun j => padded J (E j) + T
  let B := padded J ∘ F
  obtain ⟨i,hi⟩ := hl.2.2
  obtain ⟨l,li⟩ := exists_ne i
  let R := fun j => padded J (L j) + if j=l then T else 0
  have r (j) : pulled J (R j) = L j := by
    by_cases h : j=l
    · simp only [R,ite_eq_left h]; exact extra _
    · simp only [R,ite_eq_right h,add_zero]; exact pull_pad hj _
  refine ⟨padded J ∘ ρ,padded J P,A,B,R,
    fun j => ⟨(hρ j).1.mul_mul_conjTranspose_same J,(tr _).trans (hρ j).2⟩,pp,rp,
    fun j => ⟨((he j).1.mul_mul_conjTranspose_same J).add (slack_psd hj),
      (he j).2.1.mul_mul_conjTranspose_same J,?_⟩,⟨?_,?_,i,?_⟩,?_,?_,?_⟩
  · change padded J (E j) + _ + padded J (F j) = 1
    rw [add_right_comm,padded,padded,← Matrix.add_mul,← Matrix.mul_add,
      (he j).2.2,Matrix.mul_one,show T = 1 - J * Jᴴ from rfl,add_sub_cancel]
  · intro j
    refine ((hl.1 j).mul_mul_conjTranspose_same J).add ?_
    split
    · exact slack_psd hj
    · exact PosSemidef.zero
  · unfold R padded
    rw [Finset.sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,hl.2.1, Matrix.mul_one]
    simp [T]
  · simp [R,hi,li.symm,padded]
  · have t : ∑ i, (padded J ∘ ρ) i = padded J (∑ i, ρ i) := by
      simp only [padded,Function.comp_apply, Matrix.mul_sum, Matrix.sum_mul]
    rw [paperCost,paperCost,t, show padded J (∑ i, ρ i) = J * (∑ i, ρ i) * Jᴴ from rfl,
      compression_pairing,
      show Jᴴ * padded J P * J = P from pull_pad hj _]
  · unfold matchLoss
    apply Finset.sum_congr rfl
    intro j _
    change (R j * (J * ρ j * Jᴴ)).trace.re = _
    rw [compression_pairing,show Jᴴ * R j * J = L j from r j]
  · have a : pulled J ∘ A = E := funext fun j => extra (E j)
    have b : pulled J ∘ B = F := funext fun j => pull_pad hj (F j)
    rw [pull_score,a,b]

end
end Birrell.Five
