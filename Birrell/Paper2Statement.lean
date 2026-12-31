module

public import Birrell.FiniteReduction

/-! An entry point in the notation of the original finite-dimensional game.
Input matrices are unscaled. The success probability is the arithmetic
mean of twelve Born probabilities, before subtracting any exclusion loss. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder
noncomputable section

variable {ι : Type} [Fintype ι]

/-- In the order (++), (+-), (-+), (--), the requested answers are
the two bits and their product. E is the positive and F the negative effect. -/
def correctEffect (E F : Fin 3 → Matrix ι ι ℂ) : Fin 3 → Fin 4 → Matrix ι ι ℂ :=
  ![![E 0,E 0,F 0,F 0], ![E 1,F 1,E 1,F 1], ![E 2,F 2,F 2,E 2]]

def paperSuccess (ρ : Fin 4 → Matrix ι ι ℂ) (E F : Fin 3 → Matrix ι ι ℂ) : ℝ :=
  (∑ j, ∑ i, (correctEffect E F j i * ρ i).trace.re) / 12

def paperCost (P : Matrix ι ι ℂ) (ρ : Fin 4 → Matrix ι ι ℂ) : ℝ :=
  1 - (P * (∑ i, ρ i)).trace.re / 4

theorem paper_success_eq (ρ : Fin 4 → Matrix ι ι ℂ) (E F : Fin 3 → Matrix ι ι ℂ) :
    paperSuccess ρ E F = binarySuccess ρ E F := by
  have e (j : Fin 3) :
      (∑ i, (correctEffect E F j i * ρ i).trace.re)/4 =
      (E j * positiveLetters (withPrior ρ) j +
        F j * negativeLetters (withPrior ρ) j).trace.re := by
    fin_cases j <;>
      simp [Fin.sum_univ_succ, correctEffect, positiveLetters, negativeLetters,
        withPrior, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, Complex.mul_re] <;>
      ring
  unfold paperSuccess binarySuccess bornScore
  simp_rw [← e]
  rw [← Finset.sum_div]
  ring

theorem paper_cost_eq (P : Matrix ι ι ℂ) (ρ : Fin 4 → Matrix ι ι ℂ) :
    paperCost P ρ = projectorCost P (meanState ρ) := by
  simp [paperCost,projectorCost,meanState,Matrix.mul_smul,trace_smul,Complex.mul_re]
  ring

variable [DecidableEq ι] {ρ : Fin 4 → Matrix ι ι ℂ} {P : Matrix ι ι ℂ}
  {E F : Fin 3 → Matrix ι ι ℂ}

/-- The reduction for the original projector and four trace-one density
matrices, with no supplied coordinate map, cost comparison or signings. -/
theorem paper2_reduction (hρ : ∀ i, (ρ i).PosSemidef) (hn : ∀ i, (ρ i).trace = 1)
    (hh : P.IsHermitian) (hs : P * P = P) (hr : P.rank = 3)
    (he : ∀ j, (E j).PosSemidef) (hf : ∀ j, (F j).PosSemidef)
    (ht : ∀ j, E j + F j = 1) : Reduced (paperSuccess ρ E F) (paperCost P ρ) := by
  rw [paper_success_eq,paper_cost_eq]
  exact mixed_reduced (fun i => ⟨hρ i,hn i⟩) ⟨hs,hh⟩ hr.le (fun j => ⟨he j,hf j,ht j⟩)

/-- Only the last two inequalities, inside the implication, require
the upper bound from Theorem 3. -/
theorem paper2_bounds (hρ : ∀ i, (ρ i).PosSemidef) (hn : ∀ i, (ρ i).trace = 1)
    (hh : P.IsHermitian) (hs : P * P = P) (hr : P.rank = 3)
    (he : ∀ j, (E j).PosSemidef) (hf : ∀ j, (F j).PosSemidef)
    (ht : ∀ j, E j + F j = 1) :
    let p := paperSuccess ρ E F
    let q := paperCost P ρ
    p ≤ 895775/1000000 + 19/20*q ∧ p ≤ 88975/100000 + 9/8*q ∧
      p ≤ 88975/100000 + 13/8*q ∧
      (QutritCeiling → p ≤ 7/8 + 6*q ∧ p ≤ 888238/1000000 + 13/8*q) := by
  have r := paper2_reduction hρ hn hh hs hr he hf ht
  obtain ⟨h₁,h₂,h₃⟩ := reduced_shallow r
  exact ⟨h₁,h₂,h₃,fun h => ⟨(reduced_B1 h r).2.2, improved_price h r⟩⟩

end
end Birrell
