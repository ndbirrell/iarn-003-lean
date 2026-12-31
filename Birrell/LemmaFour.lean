module

public import Birrell.QutritUpper

/-! Consequences of the qutrit decoding bound for Paper 2, Lemma 4.
The earlier conditional proofs are reused with the checked theorem. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder
noncomputable section

theorem appendix_B6 {V : M 3 4} {H : Fin 3 → M 3 3} {k : Fin 3 → ℕ}
    (hv : Qutrit V) (hh : ∀ j, Vertex (H j) (k j)) :
    projectedScore V H ≤ 7/8 - (↑(∑ j, k j) : ℝ)/90 :=
  matrix_B6 qutrit_ceiling hv hh

/-- All three lines of (B1) and both bounds of slope 13/8. -/
theorem appendix_bounds {p q : ℝ} (h : Reduced p q) :
    p ≤ 895775/1000000 + 19/20*q ∧ p ≤ 88975/100000 + 9/8*q ∧
    p ≤ 7/8 + 6*q ∧ p ≤ 88975/100000 + 13/8*q ∧
    p ≤ 888238/1000000 + 13/8*q := by
  obtain ⟨a,b,c⟩ := reduced_B1 qutrit_ceiling h
  exact ⟨a,b,c,(reduced_shallow h).2.2,improved_price qutrit_ceiling h⟩

/-- Lemma 4 and the two additional prices from Appendix B, with the
original unscaled density matrices and rank-three projector. -/
theorem lemma4 {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Fin 4 → Matrix ι ι ℂ} {P : Matrix ι ι ℂ} {E F : Fin 3 → Matrix ι ι ℂ}
    (hρ : ∀ i, (ρ i).PosSemidef) (hn : ∀ i, (ρ i).trace = 1)
    (hh : P.IsHermitian) (hs : P * P = P) (hr : P.rank = 3)
    (he : ∀ j, (E j).PosSemidef) (hf : ∀ j, (F j).PosSemidef)
    (ht : ∀ j, E j + F j = 1) :
    let p := paperSuccess ρ E F
    let q := paperCost P ρ
    p ≤ 895775/1000000 + 19/20*q ∧ p ≤ 88975/100000 + 9/8*q ∧
      p ≤ 7/8 + 6*q ∧ p ≤ 88975/100000 + 13/8*q ∧ p ≤ 888238/1000000 + 13/8*q :=
  appendix_bounds (paper2_reduction hρ hn hh hs hr he hf ht)

/-- Finite shared seeds. Both the dimension and projector may depend on
the seed, and no separate leakage cap is used. -/
theorem lemma4_finite {α : Type} [Fintype α] {κ : α → Type}
    [∀ x, Fintype (κ x)] [∀ x, DecidableEq (κ x)]
    (w : α → ℝ) (ρ : ∀ x, Fin 4 → Matrix (κ x) (κ x) ℂ)
    (P : ∀ x, Matrix (κ x) (κ x) ℂ)
    (E F : ∀ x, Fin 3 → Matrix (κ x) (κ x) ℂ)
    (hw : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1)
    (hρ : ∀ x i, Density (ρ x i)) (hp : ∀ x, IsStarProjection (P x))
    (hr : ∀ x, (P x).rank ≤ 3) (he : ∀ x j, BinaryEffects (E x j) (F x j)) :
    let p := ∑ x, w x * paperSuccess (ρ x) (E x) (F x)
    let q := ∑ x, w x * paperCost (P x) (ρ x)
    p ≤ 895775/1000000 + 19/20*q ∧ p ≤ 88975/100000 + 9/8*q ∧
      p ≤ 7/8 + 6*q ∧ p ≤ 88975/100000 + 13/8*q ∧ p ≤ 888238/1000000 + 13/8*q := by
  simp only [paper_success_eq,paper_cost_eq]
  exact appendix_bounds (mixed_ensemble w ρ P E F hw ht hρ hp hr he)

end
end Birrell
