module

public import Birrell.TenDefs

@[expose] public section
set_option autoImplicit false
namespace Birrell.Ten
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp εg εp : ℝ}

/-- A rank-three flag in the physical space still incurs game
leakage, even in the case of intended dimension three. -/
theorem rank_three (hn : 3 ≤ n) (hg : 0 ≤ γ) (h : 6 ≤ b) :
    price (game n γ) 3 b ≤ 7/8 := by
  have nb : 0 ≤ b := by linarith
  apply (price_on_components (by decide) hn nb).mpr
  intro z hz
  obtain ⟨ρ,P,E,F,L,hρ,hp,hr,he,hl,rfl⟩ := singleRank_iff.mp hz
  have s := lemma4 (ρ := ρ) (P := P) (E := E) (F := F)
    (fun i => (hρ i).1) (fun i => (hρ i).2) hp.isSelfAdjoint hp.isIdempotentElem hr
    (fun j => (he j).1) (fun j => (he j).2.1) (fun j => (he j).2.2)
  exact (sub_le_self _ (mul_nonneg hg (loss_nonneg hρ hl))).trans
    (s.2.2.1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (cost_mem_unit hρ hp).1)))

/-- The ranks are counted in the intended subspace. The game and
all its prices are evaluated in the physical dimension n. -/
theorem layer_price (dim : d = D+2) (hn : d ≤ n) (hg : 0 ≤ γ) (ha : a < 1)
    (h : Regime d D a b c) (line : PlaneLine n γ a b) (t : Fin (D+1)) :
    price (game n γ) (2+t.val) b ≤ a+c*missed (uniform D) t := by
  have nb := (h.nonneg ha).1
  have hd := h.size
  have nd : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  rw [uniform_missed]
  by_cases z : t.val=0
  · rw [z,Nat.cast_zero,zero_div,mul_zero,Nat.add_zero,add_zero]
    exact (planeLine_iff (by omega) nb).mp line
  rcases h with ⟨u,k,rfl⟩ | ⟨u,k,rfl⟩
  · rw [show D*(1-a)/2*(t.val/(D:ℝ))=(1-a)*t.val/2 by field_simp]
    by_cases j : t.val=1
    · rw [j,Nat.cast_one,mul_one,show a+(1-a)/2=(1+a)/2 by ring]
      exact middle_price (by omega) hg k line (line.intercept (by omega) nb)
    have t2 : (2:ℝ) ≤ t.val := by exact_mod_cast (by omega : 2 ≤ t.val)
    apply (any_price_le_one (by omega) (by omega) hg nb).trans
    linarith only [mul_le_mul_of_nonneg_left t2 (sub_nonneg.mpr ha.le)]
  · have j : t.val=1 := by omega
    rw [j,show D=1 by omega,Nat.cast_one,div_one,mul_one]
    apply (rank_three (by omega) hg k).trans
    linarith only [le_max_left (7/8-a) (0:ℝ)]

/-- The stochastic naming kernel is included in rawRank. Presampling
does not require a new common projector for the different names. -/
theorem layer_score (dim : d = D+2) (hn : d ≤ n) (hg : 0 ≤ γ) (ha : a < 1)
    (h : Regime d D a b c) (line : PlaneLine n γ a b) (t : Fin (D+1))
    {ρ L : Fin 4 → M n n} {E F : Fin 3 → M n n} {P : M n n}
    (state : ∀ i, Density (ρ i)) (bits : ∀ j, BinaryEffects (E j) (F j))
    (sim : Simulated L) (r : IsStarProjection P) (k : P.rank=2+t.val) :
    paperSuccess ρ E F - γ*matchLoss ρ L ≤ a+c*missed (uniform D) t+b*paperCost P ρ := by
  have z : (paperCost P ρ,paperSuccess ρ E F - γ*matchLoss ρ L) ∈
      rankPairs (game n γ) (2+t.val) := by
    rw [← raw_rank_eq]
    exact subset_convexHull ℝ _ ⟨ρ,P,E,F,L,state,r,k,bits,sim,rfl⟩
  exact (price_le_iff _ (by omega : 0 < 2+t.val) (by omega) (h.nonneg ha).1).mp
    (layer_price dim hn hg ha h line t) _ z

end
end Birrell.Ten
