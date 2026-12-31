module

public import Birrell.LatBounds
public import Birrell.LatTwo

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {γ z : ℝ}

/-- Equation (qubit), including the bare two-dimensional game. -/
theorem exact_value (hd : 2 ≤ d) (hg : 0 < γ) (h : Best γ z) :
    Phi (game d γ) 2 0 = payoff γ z := by
  apply le_antisymm
  · simpa using upper hd hg h (x:=0) le_rfl
  obtain ⟨A,P,E,F,D,t,p,r,e,l,c,x,y⟩ := realize_planar hd h.1 h.2.1
  apply rank_lower hd le_rfl
  exact singleRank_iff.mpr ⟨A,P,E,F,D,t,p,r,e,l,by rw [c,x,y];rfl⟩

theorem unique_best (hg : 0 < γ) :
    ∃ z, Best γ z ∧ 0 < z ∧ z < 1/3 ∧ ∀ y, Best γ y → y = z := by
  obtain ⟨a,h,k,_,u⟩ := maximizer hg
  refine ⟨a,⟨h.le,k.le,fun t l r => (u t l r).1⟩,h,k,?_⟩
  rintro y ⟨l,r,m⟩
  exact (u y l r).2 (le_antisymm (u y l r).1 (m a h.le k.le))

theorem planar_optimum (hd : 2 ≤ d) (hg : 0 < γ) :
    IsGreatest (payoff γ '' Set.Icc 0 (1/3)) (Phi (game d γ) 2 0) := by
  obtain ⟨z,h,_⟩ := unique_best hg
  rw [exact_value hd hg h]
  refine ⟨⟨z,⟨h.1,h.2.1⟩,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact h.2.2 y hy.1 hy.2

theorem planar_numeric (hd : 2 ≤ d) :
    0.78367054121 < Phi (game d (1/5)) 2 0 ∧ Phi (game d (1/5)) 2 0 < 0.78367054122 := by
  obtain ⟨z,h,_⟩ := unique_best (by norm_num : (0:ℝ)<1/5)
  rw [exact_value hd (by norm_num) h]
  exact numeric h.1 h.2.1 h.2.2

end
end Birrell.Lat
