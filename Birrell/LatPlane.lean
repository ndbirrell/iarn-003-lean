module

public import Birrell.LatLocal
public import Birrell.LatLossMatrix
public import Birrell.LatWitnessFloor
public import Birrell.LatRecipe

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}
local notation "Mat" => M d d
variable {ρ σ : Fin 4 → M d d} {P : M d d} {t : Fin 4 → ℝ} {q : ℝ}
variable {E F : Fin 3 → M d d} {D : Fin 4 → M d d}

/-- The two estimates used in Appendix A hold *together* at the same
latitude for every pure tuple, whatever output was omitted. -/
theorem small_cost (h : ∀ i, Ray (ρ i)) (p : IsStarProjection P) (rk : P.rank=2)
    (e : ∀ j, BinaryEffects (E j) (F j)) (l : NullExclusion D)
    (sm : paperCost P ρ ≤ 1/200) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1/3 ∧ paperSuccess ρ E F ≤ win z + 1.52*paperCost P ρ ∧
      u z - paperCost P ρ/2 - 2*Real.sqrt (paperCost P ρ/3) ≤ Real.sqrt (matchLoss ρ D) := by
  obtain ⟨A,B,C,L,ra,eb,el,om,x,y,w⟩ := swap_data h e l P
  rw [← y,← x,← w]
  have k := y.le.trans sm
  obtain ⟨τ,s,j⟩ := project ra p rk (by linarith)
  obtain ⟨z,T,a⟩ := coordinates j
  exact ⟨min z (1/3),le_min a.lo (by norm_num),min_le_right _ _,binary_local j a k eb,
    matrix_loss j a k el om⟩

/-- The zero-cost envelopes for success and exclusion share a
latitude. The two coordinates are controlled before taking mixtures. -/
theorem planar_upper (h : ∀ i, Ray (ρ i)) (p : IsStarProjection P) (rk : P.rank=2)
    (e : ∀ j, BinaryEffects (E j) (F j)) (l : NullExclusion D)
    (zero : paperCost P ρ = 0) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1/3 ∧ paperSuccess ρ E F ≤ win z ∧ 1-rad z ≤ matchLoss ρ D := by
  obtain ⟨z,a,b,c,f⟩ := small_cost h p rk e l (by rw [zero];norm_num)
  rw [zero] at c f
  simp only [mul_zero,add_zero,zero_div,sub_zero,Real.sqrt_zero] at c f
  refine ⟨z,a,b,c,?_⟩
  have n := loss_nonneg (fun i => (h i).1) l
  rw [← u_sq a b,← Real.sq_sqrt n]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) f 2

/-- One physical strategy attains both coordinates for each latitude. -/
theorem planar_witness (hd : 3 ≤ d) {z : ℝ} (hz : 0 ≤ z) (ht : z ≤ 1/3) :
    ∃ (ρ : Fin 4 → M d d) (P : M d d) (E F : Fin 3 → M d d) (L : Fin 4 → M d d),
      (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
      (∀ j, BinaryEffects (E j) (F j)) ∧ NullExclusion L ∧ paperCost P ρ = 0 ∧
      paperSuccess ρ E F = win z ∧ matchLoss ρ L = 1-rad z := by
  obtain ⟨A,B,C,G,L,h,p,r,e,l,c,_,x,y⟩ := witness_exact hd le_rfl (by norm_num) hz ht
  exact ⟨A,B,C,G,L,h,p,r,e,l,c,y rfl,by simpa [u_sq hz ht] using x⟩

end
end Birrell.Lat
