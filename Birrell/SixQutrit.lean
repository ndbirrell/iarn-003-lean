module

public import Birrell.FiveExtremes
public import Birrell.EqualityStates

/-! The minimum rank-two cost for a qutrit achieving the decoding ceiling. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- The optimal qutrit has one distinguished ray Q and a planar trine.
For a rank-two projector the excess cost over 1/4 is the population
of the distinguished ray in the plane, divided by eight. -/
theorem qutrit_trine_cost {ρ : Fin 4 → M 3 3} {E F : Fin 3 → M 3 3}
    (hρ : ∀ i, Density (ρ i)) (he : ∀ j, BinaryEffects (E j) (F j))
    (eq : paperSuccess ρ E F = 7/8) :
    ∃ Q : M 3 3, RayProjector Q ∧ ∀ P : M 3 3, IsStarProjection P → P.rank = 2 →
      paperCost P ρ = 1/4 + (P*Q).trace.re/8 := by
  obtain ⟨k,g⟩ := equality_states hρ he eq
  let Q := (ρ ∘ relabel k) 0
  unfold TrineLetters at g
  have total : ∑ i, ρ i = Q + (3/2:ℂ) • (1-Q) := by
    rw [← Equiv.sum_comp (relabel k) ρ,Fin.sum_univ_succ]
    exact congrArg (Q + ·) g.total
  refine ⟨Q,g.axis,?_⟩
  intro P hp hr
  have t : P.trace.re = 2 := by rw [projection_rank_trace hp,hr];norm_num
  rw [paperCost,total,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,
    trace_add,trace_smul,smul_eq_mul,trace_sub,Complex.add_re,Complex.mul_re,Complex.sub_re,t]
  norm_num
  ring

theorem qutrit_plane_bound {γ : ℝ} (hg : 0 ≤ γ) {z : ℝ × ℝ}
    (hz : z ∈ singleRank (game 3 γ) 2) :
    z.2 ≤ 7/8 ∧ (z.2 = 7/8 → 1/4 ≤ z.1) := by
  obtain ⟨ρ,P,E,F,L,hρ,hp,hr,he,hl,rfl⟩ := singleRank_iff.mp hz
  have s := theorem3_upper (ρ := ρ) (E := E) (F := F)
    (fun i => (hρ i).1) (fun i => (hρ i).2)
    (fun j => (he j).1) (fun j => (he j).2.1) (fun j => (he j).2.2)
  have m := sub_le_self (paperSuccess ρ E F) (mul_nonneg hg (loss_nonneg hρ hl))
  refine ⟨m.trans s,?_⟩
  intro e
  obtain ⟨Q,hq,t⟩ := qutrit_trine_cost hρ he (le_antisymm s (e ▸ m))
  have p : P.PosSemidef := by
    have u := posSemidef_conjTranspose_mul_self P
    rwa [show Pᴴ=P from hp.isSelfAdjoint,show P*P=P from hp.isIdempotentElem] at u
  change 1/4 ≤ paperCost P ρ
  rw [t P hp hr]
  exact le_add_of_nonneg_right (div_nonneg (pairing_nonneg p hq.psd) (by norm_num))

theorem qutrit_plane_point (γ : ℝ) :
    (1/4,7/8) ∈ singleRank (game 3 γ) 2 := by
  obtain ⟨ρ,E,F,L,hρ,he,hs,hl,ht,z,_,hm⟩ := qutrit_attainment
  have hn : NullExclusion L := ⟨hl,ht,2,z⟩
  have hz : matchLoss ρ L = 0 := by rw [matchLoss,← Complex.re_sum,hm]; rfl
  obtain ⟨Q,hq,t⟩ := qutrit_trine_cost hρ he hs
  have proj : IsStarProjection Q := ⟨hq.square,hq.psd.isHermitian⟩
  have rank : (1-Q).rank = 2 := by
    have r := projection_rank_trace proj.one_sub
    norm_num [trace_sub,hq.tr] at r
    exact_mod_cast r.symm
  refine singleRank_iff.mpr ⟨ρ,1-Q,E,F,L,hρ,proj.one_sub,rank,he,hn,?_⟩
  rw [t _ proj.one_sub rank,Matrix.sub_mul,Matrix.one_mul,hq.square,sub_self,hs,hz]
  simp

end
end Birrell.Five
