module

public import Birrell.FiveGame
public import Birrell.FiveLines

@[expose] public section
set_option autoImplicit false
namespace Birrell.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d k : ℕ} {γ a b : ℝ}

theorem cost_of_mean (ρ : Fin 4 → M d d) (P : M d d) :
    projectorCost P ((1/4:ℂ) • ∑ i, ρ i) = paperCost P ρ := by
  rw [projectorCost,paperCost,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re]
  norm_num
  ring

/-- The game-only points are exactly the four input states and POVMs of
the paper, with the projector chosen in the given ambient dimension. -/
theorem singleRank_iff {z : ℝ × ℝ} :
    z ∈ singleRank (game d γ) k ↔
    ∃ (ρ : Fin 4 → M d d) (P : M d d) (E F : Fin 3 → M d d) (L : Fin 4 → M d d),
      (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = k ∧
      (∀ j, BinaryEffects (E j) (F j)) ∧ NullExclusion L ∧
      z = (paperCost P ρ,paperSuccess ρ E F - γ*matchLoss ρ L) := by
  constructor
  · rintro ⟨⟨w,P⟩,⟨hw,hp⟩,rfl⟩
    obtain ⟨ρ,E,F,L,hρ,he,hl,rfl⟩ := plays_iff.mp hw
    exact ⟨ρ,P,E,F,L,hρ,hp.1,hp.2,he,hl,Prod.ext (cost_of_mean ρ P) rfl⟩
  · rintro ⟨ρ,P,E,F,L,hρ,hp,hr,he,hl,rfl⟩
    refine ⟨(((1/4:ℂ) • ∑ i, ρ i,paperSuccess ρ E F - γ*matchLoss ρ L),P),
      ⟨plays_iff.mpr ⟨ρ,E,F,L,hρ,he,hl,rfl⟩,hp,hr⟩,?_⟩
    exact Prod.ext (cost_of_mean ρ P) rfl

/-- The plane hypothesis in Theorem 5, including both endpoints. -/
def PlaneLine (d : ℕ) (γ a b : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, Phi (game d γ) 2 x ≤ a+b*x

theorem planeLine_iff (hd : 2 ≤ d) (hb : 0 ≤ b) :
    PlaneLine d γ a b ↔ price (game d γ) 2 b ≤ a :=
  (price_iff_line (by decide) hd hb).symm

/-- Bounds on the two game measurements before imposing any rank cost. -/
theorem success_le_one {ρ : Fin 4 → M d d} {E F : Fin 3 → M d d}
    (hρ : ∀ i, Density (ρ i)) (he : ∀ j, BinaryEffects (E j) (F j)) :
    paperSuccess ρ E F ≤ 1 := by
  have t (j : Fin 3) (i : Fin 4) :
      (E j * ρ i).trace.re ≤ 1 ∧ (F j * ρ i).trace.re ≤ 1 := by
    have h : ((E j + F j)*ρ i).trace.re = 1 := by rw [(he j).2.2,Matrix.one_mul,(hρ i).2]; rfl
    rw [Matrix.add_mul,trace_add,Complex.add_re] at h
    constructor
    · linarith only [h,pairing_nonneg (he j).2.1 (hρ i).1]
    · linarith only [h,pairing_nonneg (he j).1 (hρ i).1]
  have c (j : Fin 3) (i : Fin 4) :
      (correctEffect E F j i * ρ i).trace.re ≤ 1 := by
    have o : correctEffect E F j i = E j ∨ correctEffect E F j i = F j := by
      fin_cases j <;> fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases o with r|r
    · rw [r]; exact (t j i).1
    · rw [r]; exact (t j i).2
  unfold paperSuccess
  have ub : (∑ j, ∑ i, (correctEffect E F j i * ρ i).trace.re) ≤ ∑ _ : Fin 3, ∑ _ : Fin 4, (1:ℝ) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => c j i
  norm_num at ub
  linarith

theorem any_price_le_one (lo : 0 < k) (hi : k ≤ d) (hg : 0 ≤ γ) (hb : 0 ≤ b) :
    price (game d γ) k b ≤ 1 := by
  apply (price_on_components lo hi hb).mpr
  intro z hz
  have nq := (rank_cost (G := game d γ) (k := k) (x := z) (subset_convexHull ℝ _ hz)).1
  apply le_add_of_le_of_nonneg _ (mul_nonneg hb nq)
  obtain ⟨ρ,P,E,F,L,hρ,_,_,he,hl,rfl⟩ := singleRank_iff.mp hz
  exact (sub_le_self _ (mul_nonneg hg (loss_nonneg hρ hl))).trans (success_le_one hρ he)

end
end Birrell.Five
