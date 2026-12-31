module

public import Birrell.SignedGame
public import Birrell.BinaryEffects

/-! From the probability of a correct outcome to the attained optimum.
The two matrices for a question sum the preparations with the indicated
answer. Each preparation here includes its prior probability 1/4. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

/-- The complex trace in the manuscript has zero imaginary part. -/
theorem BalancedSign.trace_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {A W : Matrix ι ι ℂ} (h : BalancedSign A W) :
    (W*A).trace = (traceNorm A : ℂ) := by
  obtain ⟨V,d,_,e,_⟩ := h.basis
  rw [h.product, e, spectral_abs, spectral_trace, spectral_traceNorm]

def positiveLetters {α : Type} [Add α] (ρ : Fin 4 → α) : Fin 3 → α :=
  ![ρ 0 + ρ 1, ρ 0 + ρ 2, ρ 0 + ρ 3]

def negativeLetters {α : Type} [Add α] (ρ : Fin 4 → α) : Fin 3 → α :=
  ![ρ 2 + ρ 3, ρ 1 + ρ 3, ρ 1 + ρ 2]

theorem letter_difference {α : Type} [AddCommGroup α] (ρ : Fin 4 → α) (j : Fin 3) :
    positiveLetters ρ j - negativeLetters ρ j = walsh ρ j := by
  fin_cases j <;> simp [positiveLetters, negativeLetters, walsh] <;> abel

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- Average over the three questions of the correct-outcome probabilities. -/
def bornScore (ρ : Fin 4 → Mat) (E F : Fin 3 → Mat) : ℝ :=
  (∑ j, (E j * positiveLetters ρ j + F j * negativeLetters ρ j).trace.re)/3

theorem correct_outcomes {A B E F : Mat} (ht : (A+B).trace = 1) (he : E+F = 1) :
    (E*A + F*B).trace.re = (1 + ((E-F)*(A-B)).trace.re)/2 := by
  have t : ((E + F) * (A + B)).trace.re = 1 := by
    rw [he, Matrix.one_mul, ht, Complex.one_re]
  simp only [Matrix.mul_add, Matrix.add_mul, trace_add, Complex.add_re] at t
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_add, trace_sub, Complex.add_re,
    Complex.sub_re]
  linarith

/-- This identity also applies to prior-weighted mixed preparations. -/
theorem born_formula {ρ : Fin 4 → Mat} {E F : Fin 3 → Mat}
    (ht : ∀ i, (ρ i).trace = 1/4) (he : ∀ j, E j + F j = 1) :
    bornScore ρ E F = 1/2 + (∑ j, ((E j - F j) * walsh ρ j).trace.re)/6 := by
  have step (j : Fin 3) :
      (E j * positiveLetters ρ j + F j * negativeLetters ρ j).trace.re =
        (1 + ((E j - F j) * walsh ρ j).trace.re)/2 := by
    have tr : (positiveLetters ρ j + negativeLetters ρ j).trace = 1 := by
      fin_cases j <;> norm_num [positiveLetters, negativeLetters, trace_add, ht]
    rw [correct_outcomes tr (he j), letter_difference]
  unfold bornScore
  simp_rw [step]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

variable {U : M 3 4} {b : M 1 4}

theorem born_eq_score (hn : UnitColumns U b) {E F : Fin 3 → Op}
    (he : ∀ j, BinaryEffects (E j) (F j)) :
    bornScore (prep U b) E F = score U b (fun j => E j - F j) :=
  born_formula (prep_trace hn) (fun j => (he j).2.2)

/-- Every binary POVM is bounded by the sum of the three trace norms. -/
theorem born_le_optimalScore (hn : UnitColumns U b) {E F : Fin 3 → Op}
    (he : ∀ j, BinaryEffects (E j) (F j)) :
    bornScore (prep U b) E F ≤ optimalScore U b := by
  rw [born_eq_score hn he]
  exact score_le_optimalScore _ _ fun j => (he j).observable

/-- Exact maximum over POVMs. The optimal measurements are projective,
with the two-dimensional outcome spaces specified by the balanced signs. -/
theorem optimal_binary_measurement (hn : UnitColumns U b) :
    ∃ (R : Readout) (E F : Fin 3 → Op),
      (∀ j, BalancedSign (walsh (prep U b) j) (R.obs j)) ∧
      (∀ j, BinaryEffects (E j) (F j) ∧ E j - F j = R.obs j ∧
        E j * E j = E j ∧ F j * F j = F j) ∧
      bornScore (prep U b) E F = optimalScore U b ∧
      ∀ G H : Fin 3 → Op, (∀ j, BinaryEffects (G j) (H j)) →
        bornScore (prep U b) G H ≤ bornScore (prep U b) E F := by
  obtain ⟨R,hw⟩ := simultaneous_signing U b
  let E := fun j => plusEffect (R.obs j)
  let F := fun j => plusEffect (-R.obs j)
  have ef (j : Fin 3) : BinaryEffects (E j) (F j) ∧ E j - F j = R.obs j :=
    reflection_effects (hw j).herm (hw j).involution
  have eq : bornScore (prep U b) E F = optimalScore U b := by
    rw [born_eq_score hn (fun j => (ef j).1), show (fun j => E j - F j) = R.obs from
      funext (fun j => (ef j).2), score_optimal hw]
  refine ⟨R,E,F,hw,?_,eq,fun _ _ h => (born_le_optimalScore hn h).trans_eq eq.symm⟩
  intro j
  exact ⟨(ef j).1, (ef j).2, (plusEffect_projector (hw j).herm (hw j).involution).2,
    (plusEffect_projector (hw j).herm.neg (by rw [neg_mul, mul_neg, neg_neg,
      (hw j).involution])).2⟩

/-- Convert the finite shared-seed model in adapted coordinates directly
from Born probabilities into the reduction consumed by reduced_shallow
and reduced_B1. No cap on individual costs is imposed. -/
theorem born_ensemble {n : ℕ} (w : Fin n → ℝ) (U : Fin n → M 3 4)
    (b : Fin n → M 1 4) (E F : Fin n → Fin 3 → Op)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hn : ∀ i, UnitColumns (U i) (b i)) (hc : ∀ i, U i * (b i)ᴴ = 0)
    (he : ∀ i j, BinaryEffects (E i j) (F i j)) :
    Reduced (∑ i, w i * bornScore (prep (U i) (b i)) (E i) (F i))
      (∑ i, w i * cost (b i)) := by
  simp_rw [fun i => born_eq_score (hn i) (he i)]
  exact signing_ensemble w U b (fun i j => E i j - F i j) hw ht hn hc
    (fun i j => (he i j).observable)

/-- Regression case where all four letters agree. Every question has a
four-dimensional kernel, yet the optimum is still attained in Readout. -/
theorem identical_letters (U : M 3 4) (b : M 1 4)
    (same : ∀ i, prep U b i = prep U b 0) :
    ∃ R : Readout, (∀ j, BalancedSign 0 (R.obs j)) ∧
      score U b R.obs = 1/2 ∧ optimalScore U b = 1/2 := by
  have z (j : Fin 3) : walsh (prep U b) j = 0 := by
    fin_cases j <;> simp [walsh, same 1, same 2, same 3]
  obtain ⟨R,hw⟩ := simultaneous_signing U b
  have e : score U b R.obs = 1/2 := by simp [score,z]
  refine ⟨R,?_,e,(score_optimal hw).symm.trans e⟩
  intro j
  rw [← z j]
  exact hw j

end
end Birrell
