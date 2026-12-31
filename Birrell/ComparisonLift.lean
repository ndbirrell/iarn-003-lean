module

public import Birrell.ComparisonDecoder

/-! Comparison constructions in Appendix B. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

variable {J : Matrix ι (Fin 4) ℂ} {ρ : Fin 4 → M 4 4}

/-- Extend by a zero block in the extra dimensions. -/
def padded (J : Matrix ι (Fin 4) ℂ) (A : M 4 4) := J * A * Jᴴ

def pulled (J : Matrix ι (Fin 4) ℂ) (A : Mat) := Jᴴ * A * J

omit [DecidableEq ι] in
theorem pull_pad (hj : Jᴴ * J = 1) (A : M 4 4) :
    pulled J (padded J A) = A := by
  rw [pulled,padded,← Matrix.mul_assoc,← Matrix.mul_assoc,hj,
    Matrix.one_mul, Matrix.mul_assoc,hj,Matrix.mul_one]

theorem slack_psd (hj : Jᴴ * J = 1) : (1 - J * Jᴴ).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1 - J * Jᴴ)
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub (J * Jᴴ),Matrix.mul_one,
    ← Matrix.mul_assoc,Matrix.mul_assoc J Jᴴ J,hj,Matrix.mul_one,sub_self,sub_zero] at h
  exact h

omit [DecidableEq ι] in
theorem pad_pure (hj : Jᴴ * J = 1) {A : M 4 4} (ha : Density A ∧ A * A = A) :
    Density (padded J A) ∧ padded J A * padded J A = padded J A := by
  unfold padded
  refine ⟨⟨ha.1.1.mul_mul_conjTranspose_same J,?_⟩,?_⟩
  · rw [trace_mul_comm,← Matrix.mul_assoc,hj,Matrix.one_mul,ha.1.2]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.mul_assoc (J * A) Jᴴ J,
      hj,Matrix.mul_one, Matrix.mul_assoc J A A,ha.2]

omit [DecidableEq ι] in
theorem pull_score (J : Matrix ι (Fin 4) ℂ) (ρ : Fin 4 → M 4 4) (E F : Fin 3 → Mat) :
    paperSuccess (padded J ∘ ρ) E F = paperSuccess ρ (pulled J ∘ E) (pulled J ∘ F) := by
  have e (j : Fin 3) (i : Fin 4) :
      pulled J (correctEffect E F j i) =
      correctEffect (pulled J ∘ E) (pulled J ∘ F) j i := by
    fin_cases j <;> fin_cases i <;> rfl
  unfold paperSuccess
  simp only [Function.comp_apply, padded,compression_pairing, ← e, pulled]

theorem pad_decoder (hj : Jᴴ * J = 1) {p : ℝ} (h : BestDecoder ρ p) :
    BestDecoder (padded J ∘ ρ) p := by
  constructor
  · obtain ⟨E,F,he,hs⟩ := h.1
    let G := fun j => padded J (E j) + (1 - J * Jᴴ)
    let H := padded J ∘ F
    refine ⟨G,H,fun j => ⟨((he j).1.mul_mul_conjTranspose_same J).add (slack_psd hj),
      (he j).2.1.mul_mul_conjTranspose_same J,?_⟩,?_⟩
    · change padded J (E j) + _ + padded J (F j) = 1
      rw [add_right_comm, padded, padded,← Matrix.add_mul,← Matrix.mul_add,
        (he j).2.2, Matrix.mul_one, add_sub_cancel]
    · have ge : pulled J ∘ G = E := by
        funext j
        have t : pulled J (1 - J * Jᴴ) = 0 := by
          rw [pulled, Matrix.mul_sub, Matrix.mul_one,← Matrix.mul_assoc,hj,
            Matrix.one_mul,sub_self,Matrix.zero_mul]
        change pulled J (padded J (E j) + _) = _
        rw [pulled, Matrix.mul_add, Matrix.add_mul]
        exact (congrArg₂ (· + ·) (pull_pad hj (E j)) t).trans (add_zero _)
      have hf : pulled J ∘ H = F := funext fun j => pull_pad hj (F j)
      rw [pull_score,ge,hf,hs]
  · rintro _ ⟨E,F,he,rfl⟩
    rw [pull_score]
    refine h.2 ⟨_,_,fun j => ⟨(he j).1.conjTranspose_mul_mul_same J,
      (he j).2.1.conjTranspose_mul_mul_same J,?_⟩,rfl⟩
    simp only [← Matrix.add_mul,← Matrix.mul_add,
      (he j).2.2,Matrix.mul_one,hj]

theorem pad_exclusion (hj : Jᴴ * J = 1) {D : Fin 3 → M 4 4}
    (hd : ∀ j, (D j).PosSemidef) (hs : ∑ j, D j = 1)
    (hz : ∀ j : Fin 3, (D j * ρ j.succ).trace = 0) :
    ∃ C, NullExclusion C ∧ matchLoss (padded J ∘ ρ) C = 0 := by
  let C : Fin 4 → Mat := ![0,padded J (D 0) + (1 - J * Jᴴ),padded J (D 1),padded J (D 2)]
  have eq (j) : pulled J (C (Fin.succ j)) = D j := by
    fin_cases j
    · change pulled J (padded J (D 0) + _) = _
      rw [pulled,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub, Matrix.mul_one,
        ← Matrix.mul_assoc Jᴴ J Jᴴ,hj, Matrix.one_mul,sub_self,Matrix.zero_mul,add_zero]
      exact pull_pad hj _
    · exact pull_pad hj _
    · exact pull_pad hj _
  refine ⟨C,⟨?_,?_,0,rfl⟩,?_⟩
  · intro i
    fin_cases i
    · exact PosSemidef.zero
    · exact ((hd 0).mul_mul_conjTranspose_same J).add (slack_psd hj)
    · exact (hd 1).mul_mul_conjTranspose_same J
    · exact (hd 2).mul_mul_conjTranspose_same J
  · rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at hs
    change D 0 + (D 1 + D 2) = 1 at hs
    have h : padded J (D 0) + (padded J (D 1) + padded J (D 2)) = J * Jᴴ := by
      rw [padded,padded,padded,← Matrix.add_mul,← Matrix.mul_add,← Matrix.add_mul,
        ← Matrix.mul_add,hs,Matrix.mul_one]
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
    change 0 + (padded J (D 0) + (1 - J * Jᴴ) + (padded J (D 1) + padded J (D 2))) = 1
    rw [zero_add,add_right_comm,h,add_sub_cancel]
  · rw [matchLoss,Fin.sum_univ_succ, show C 0 = 0 from rfl, Matrix.zero_mul,
      trace_zero, Complex.zero_re,zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    change (C j.succ * (J * ρ j.succ * Jᴴ)).trace.re = 0
    rw [compression_pairing, show Jᴴ * C j.succ * J = D j from eq j,hz j,Complex.zero_re]

end
end Birrell
