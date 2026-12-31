module

public import Birrell.TenResults

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal.Ex
open Matrix Lat.Trine Monitor Ten
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section

set_option maxHeartbeats 900000

variable {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable {J : Matrix ι (Fin n) ℂ}
omit [DecidableEq ι] in
private theorem pull_pad (hj : Jᴴ * J = 1) (A : M n n) :
    Lat.Trine.pulled J (Lat.Trine.padded J A) = A := by
  rw [Lat.Trine.pulled,Lat.Trine.padded,← Matrix.mul_assoc,← Matrix.mul_assoc,hj,
    Matrix.one_mul, Matrix.mul_assoc,hj,Matrix.mul_one]

private theorem slack_psd (hj : Jᴴ * J = 1) : (1 - J * Jᴴ).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1 - J * Jᴴ)
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub (J * Jᴴ),Matrix.mul_one,
    ← Matrix.mul_assoc,Matrix.mul_assoc J Jᴴ J,hj,Matrix.mul_one,sub_self,sub_zero] at h
  exact h

omit [DecidableEq ι] in
private theorem pull_score (J : Matrix ι (Fin n) ℂ) (ρ : Fin 4 → M n n) (E F : Fin 3 → Mat) :
    paperSuccess (Lat.Trine.padded J ∘ ρ) E F = paperSuccess ρ (Lat.Trine.pulled J ∘ E) (Lat.Trine.pulled J ∘ F) := by
  have e (j : Fin 3) (i : Fin 4) :
      Lat.Trine.pulled J (correctEffect E F j i) =
      correctEffect (Lat.Trine.pulled J ∘ E) (Lat.Trine.pulled J ∘ F) j i := by
    fin_cases j <;> fin_cases i <;> rfl
  unfold paperSuccess
  simp only [Function.comp_apply, Lat.Trine.padded,compression_pairing, ← e, Lat.Trine.pulled]


theorem place {J : M n 3} (hj : Jᴴ * J = 1)
    {ρ L : Fin 4 → M 3 3} {E F : Fin 3 → M 3 3}
    (hρ : ∀ i, Density (ρ i)) (he : ∀ j, BinaryEffects (E j) (F j))
    (hl : NullExclusion L) :
    ∃ (A B : Fin 3 → M n n) (R : Fin 4 → M n n),
      (∀ i, Density ((Lat.Trine.padded J ∘ ρ) i)) ∧
      (∀ j, BinaryEffects (A j) (B j)) ∧ NullExclusion R ∧
      matchLoss (Lat.Trine.padded J ∘ ρ) R = matchLoss ρ L ∧
      paperSuccess (Lat.Trine.padded J ∘ ρ) A B = paperSuccess ρ E F := by
  have tr (X : M 3 3) : (Lat.Trine.padded J X).trace = X.trace := by
    rw [Lat.Trine.padded,trace_mul_comm,← Matrix.mul_assoc,hj,Matrix.one_mul]
  let T := 1 - J * Jᴴ
  have extra (X : M 3 3) : Lat.Trine.pulled J (Lat.Trine.padded J X + T) = X := by
    unfold T
    rw [Lat.Trine.pulled,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc Jᴴ J Jᴴ,hj, Matrix.one_mul,sub_self,Matrix.zero_mul,add_zero]
    exact pull_pad hj _
  let A := fun j => Lat.Trine.padded J (E j) + T
  let B := Lat.Trine.padded J ∘ F
  obtain ⟨i,hi⟩ := hl.2.2
  obtain ⟨l,li⟩ := exists_ne i
  let R := fun j => Lat.Trine.padded J (L j) + if j=l then T else 0
  have r (j) : Lat.Trine.pulled J (R j) = L j := by
    by_cases h : j=l
    · simp only [R,ite_eq_left h]; exact extra _
    · simp only [R,ite_eq_right h,add_zero]; exact pull_pad hj _
  refine ⟨A,B,R,
    fun j => ⟨(hρ j).1.mul_mul_conjTranspose_same J,(tr _).trans (hρ j).2⟩,
    fun j => ⟨((he j).1.mul_mul_conjTranspose_same J).add (slack_psd hj),
      (he j).2.1.mul_mul_conjTranspose_same J,?_⟩,⟨?_,?_,i,?_⟩,?_,?_⟩
  · change Lat.Trine.padded J (E j) + _ + Lat.Trine.padded J (F j) = 1
    rw [add_right_comm,Lat.Trine.padded,Lat.Trine.padded,← Matrix.add_mul,← Matrix.mul_add,
      (he j).2.2,Matrix.mul_one,show T = 1 - J * Jᴴ from rfl,add_sub_cancel]
  · intro j
    refine ((hl.1 j).mul_mul_conjTranspose_same J).add ?_
    split
    · exact slack_psd hj
    · exact PosSemidef.zero
  · unfold R Lat.Trine.padded
    rw [Finset.sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,hl.2.1, Matrix.mul_one]
    simp [T]
  · simp [R,hi,li.symm,Lat.Trine.padded]
  · unfold matchLoss
    apply Finset.sum_congr rfl
    intro j _
    change (R j * (J * ρ j * Jᴴ)).trace.re = _
    rw [compression_pairing,show Jᴴ * R j * J = L j from r j]
  · have a : Lat.Trine.pulled J ∘ A = E := funext fun j => extra (E j)
    have b : Lat.Trine.pulled J ∘ B = F := funext fun j => pull_pad hj (F j)
    rw [pull_score,a,b]

end
end Birrell.Cal.Ex
