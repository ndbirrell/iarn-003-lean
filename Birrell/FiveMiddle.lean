module

public import Birrell.FiveExtremes
public import Birrell.CWitness

@[expose] public section
set_option autoImplicit false
namespace Birrell.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {γ a b : ℝ}

/-- A dimension-four, zero-loss plane example tests the intercept of
every proposed line in the fixed-dimensional game. -/
theorem PlaneLine.test (h : PlaneLine d γ a b) (hd : 4 ≤ d) (hb : 0 ≤ b)
    {ρ : Fin 4 → M 4 4} {P : M 4 4} {E F : Fin 3 → M 4 4} {L : Fin 4 → M 4 4}
    (hρ : ∀ i, Density (ρ i)) (hp : IsStarProjection P) (hr : P.rank = 2)
    (he : ∀ j, BinaryEffects (E j) (F j)) (hl : NullExclusion L)
    (hz : matchLoss ρ L = 0) : paperSuccess ρ E F ≤ a+b*paperCost P ρ := by
  have p := (planeLine_iff (by omega) hb).mp h
  have z : (paperCost P ρ,paperSuccess ρ E F) ∈ singleRank (game 4 γ) 2 :=
    singleRank_iff.mpr ⟨ρ,P,E,F,L,hρ,hp,hr,he,hl,by rw [hz,mul_zero,sub_zero]⟩
  exact (price_on_components (by decide) (by omega) hb).mp p _ (four_subset hd z)

theorem PlaneLine.witness (h : PlaneLine d γ a b) (hd : 4 ≤ d) (hb : 0 ≤ b) :
    Decode.pStar ≤ a+b*Decode.eStar := by
  obtain ⟨ρ,P,E,F,L,hρ,hp,hr,hc,he,hs,hl,hz⟩ := Decode.AppendixC_witness
  have t := h.test hd hb hρ hp hr he hl hz
  rw [hc] at t
  exact hs.trans t

/-- The rank-three component at positive penalty. A rank-three line
for binary success also bounds the penalized score. -/
theorem middle_price (hd : 4 ≤ d) (hg : 0 ≤ γ) (hb : 19/20 ≤ b)
    (h : PlaneLine d γ a b) (ha : 7795/10000 ≤ a) :
    price (game d γ) 3 b ≤ (1+a)/2 := by
  have nn : 0 ≤ b := by linarith
  apply (price_on_components (by decide) (by omega) nn).mpr
  intro z hz
  obtain ⟨ρ,P,E,F,L,hρ,hp,hr,he,hl,rfl⟩ := singleRank_iff.mp hz
  have s := lemma4 (ρ := ρ) (P := P) (E := E) (F := F)
    (fun i => (hρ i).1) (fun i => (hρ i).2) hp.isSelfAdjoint hp.isIdempotentElem hr
    (fun j => (he j).1) (fun j => (he j).2.1) (fun j => (he j).2.2)
  exact (sub_le_self _ (mul_nonneg hg (loss_nonneg hρ hl))).trans
    (rank_three_comparison hb ha (h.witness hd nn) (cost_mem_unit hρ hp).1 s.1 s.2.1)

end
end Birrell.Five
