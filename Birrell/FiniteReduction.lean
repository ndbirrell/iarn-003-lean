module

public import Birrell.MixedRefinement

/-! Projector comparison in the original finite-dimensional game.
Mixing uses different numbers of pure tuples at different seeds and does
not assume a bound on any individual state's leakage. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

/-- Flatten a finite family of reduction witnesses into the single
finite ensemble of the Appendix B interface. -/
theorem Reduced.finite_average {α : Type} [Fintype α] (v p q : α → ℝ)
    (hv : ∀ x, 0 ≤ v x) (ht : ∑ x, v x = 1)
    (hr : ∀ x, Reduced (p x) (q x)) :
    Reduced (∑ x, v x * p x) (∑ x, v x * q x) := by
  classical
  unfold Reduced at hr
  choose n w a h using hr
  let S := Σ x, Fin (n x)
  let e := (Fintype.equivFin S).symm
  let u (s : S) := v s.1 * w s.1 s.2
  let b (s : S) := a s.1 s.2
  have avg (f : Adapted → ℝ) :
      ∑ i, u (e i) * f (b (e i)) = ∑ x, v x * ∑ j, w x j * f (a x j) := by
    rw [Equiv.sum_comp e (fun s => u s * f (b s)), Fintype.sum_sigma]
    simp only [u,b,mul_assoc,Finset.mul_sum]
  refine ⟨Fintype.card S,fun i => u (e i),fun i => b (e i),?_,?_,?_,?_⟩
  · exact fun i => mul_nonneg (hv _) ((h _).1 _)
  · rw [Equiv.sum_comp e u, Fintype.sum_sigma]
    simp only [u,← Finset.mul_sum,fun x => (h x).2.1,mul_one,ht]
  · rw [avg Adapted.p]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x).2.2.1 (hv x)
  · rw [avg Adapted.q]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x).2.2.2 (hv x)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {ρ : Fin 4 → Matrix ι ι ℂ} {P : Matrix ι ι ℂ} {E F : Fin 3 → Matrix ι ι ℂ}

/-- For arbitrary density matrices, compare to the originally supplied
projector after averaging the pure-tuple costs. -/
theorem mixed_reduced (hρ : ∀ i, Density (ρ i)) (hp : IsStarProjection P)
    (hr : P.rank ≤ 3) (he : ∀ j, BinaryEffects (E j) (F j)) :
    Reduced (binarySuccess ρ E F) (projectorCost P (meanState ρ)) := by
  obtain ⟨v,A,hv,ht,ha,mix⟩ := simultaneous_refinement hρ
  rw [refinement_score mix E F, refinement_cost ht mix P]
  exact Reduced.finite_average v _ _ hv ht fun x => pure_reduced (ha x) hp hr he

/-- All finite dimensions and arbitrary mixed preparations. The two
shallow slopes and the direct 13/8 bound require no qutrit hypothesis. -/
theorem mixed_shallow (hρ : ∀ i, Density (ρ i)) (hp : IsStarProjection P)
    (hr : P.rank ≤ 3) (he : ∀ j, BinaryEffects (E j) (F j)) :
    let p := binarySuccess ρ E F
    let q := projectorCost P (meanState ρ)
    p ≤ 895775/1000000 + 19/20*q ∧ p ≤ 88975/100000 + 9/8*q ∧
      p ≤ 88975/100000 + 13/8*q :=
  reduced_shallow (mixed_reduced hρ hp hr he)

theorem mixed_B1 (h3 : QutritCeiling) (hρ : ∀ i, Density (ρ i)) (hp : IsStarProjection P)
    (hr : P.rank ≤ 3) (he : ∀ j, BinaryEffects (E j) (F j)) :
    Lines (binarySuccess ρ E F) (projectorCost P (meanState ρ)) :=
  reduced_B1 h3 (mixed_reduced hρ hp hr he)

/-- The state space and projector can depend on the finite shared seed. -/
theorem mixed_ensemble {α : Type} [Fintype α] {κ : α → Type}
    [∀ x, Fintype (κ x)] [∀ x, DecidableEq (κ x)]
    (v : α → ℝ) (σ : ∀ x, Fin 4 → Matrix (κ x) (κ x) ℂ)
    (Q : ∀ x, Matrix (κ x) (κ x) ℂ)
    (G H : ∀ x, Fin 3 → Matrix (κ x) (κ x) ℂ)
    (hv : ∀ x, 0 ≤ v x) (ht : ∑ x, v x = 1)
    (hσ : ∀ x i, Density (σ x i)) (hp : ∀ x, IsStarProjection (Q x))
    (hr : ∀ x, (Q x).rank ≤ 3) (he : ∀ x j, BinaryEffects (G x j) (H x j)) :
    Reduced (∑ x, v x * binarySuccess (σ x) (G x) (H x))
      (∑ x, v x * projectorCost (Q x) (meanState (σ x))) :=
  Reduced.finite_average v _ _ hv ht fun x => mixed_reduced (hσ x) (hp x) (hr x) (he x)

end
end Birrell
