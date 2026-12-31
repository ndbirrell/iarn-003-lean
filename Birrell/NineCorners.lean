module

public import Birrell.NinePlay

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}

private theorem reset_p {ρ : Fin 4 → M d d} (a : ∀ i, Density (ρ i)) :
    paperSuccess ρ (fun _ => 1) (fun _ => 0) = 1/2 := by
  norm_num [paperSuccess,correctEffect,Fin.sum_univ_three,Fin.sum_univ_four,fun i => (a i).2]

private theorem reset_L {ρ : Fin 4 → M d d} (a : ∀ i, Density (ρ i)) :
    matchLoss ρ ![1,0,0,0] = 1 := by
  norm_num [matchLoss,Fin.sum_univ_four,fun i => (a i).2]

private theorem reset_D (d : ℕ) :
    NullExclusion (![1,0,0,0] : Fin 4 → M d d) := by
  refine ⟨?_,by simp [Fin.sum_univ_four],⟨1,rfl⟩⟩
  intro i
  fin_cases i
  · exact PosSemidef.one
  all_goals exact PosSemidef.zero

/-- Replace one readout at a time. A constant binary answer is fair
on the four equiprobable letters. The detector may discard all its
passes or all its auxiliary identifications independently. -/
theorem Play.corners (f : Play d D m v p L) :
    Play d D m v (1/2) L ∧ Play d D m v p 1 ∧ Play d D m 1 p L ∧ Play d D 1 v p L := by
  apply Play.build (U:=fun m v p L =>
    Play d D m v (1/2) L ∧ Play d D m v p 1 ∧ Play d D m 1 p L ∧ Play d D 1 v p L) f
  · rintro m v p L ⟨ρ,E,F,R,S,H,σ,a,b,c,g,k⟩
    simp only [Prod.mk.injEq] at k
    obtain ⟨rfl,rfl,rfl,rfl⟩ := k
    refine ⟨play_of_trial ⟨ρ,fun _ => 1,fun _ => 0,R,S,H,σ,a,
      fun _ => ⟨PosSemidef.one,PosSemidef.zero,add_zero _⟩,c,g,?_⟩,
      play_of_trial ⟨ρ,E,F,![1,0,0,0],S,H,σ,a,b,reset_D d,g,?_⟩,
      play_of_trial ⟨ρ,E,F,R,S,fun _ => 0,σ,a,b,c,?_,?_⟩,
      play_of_trial ⟨ρ,E,F,R,0,H,σ,a,b,c,?_,?_⟩⟩
    · rw [reset_p a]
    · rw [reset_L a]
    · exact ⟨g.1,fun _ => PosSemidef.zero,by simpa using detector_complement g,g.2.2.2⟩
    · simp [auxError]
    · refine ⟨PosSemidef.zero,g.2.1,?_,g.2.2.2⟩
      convert g.2.2.1.add g.1 using 1
      abel
    · simp [paperCost]
  · rintro m v p L x y z w t ⟨h,i,j,k⟩ ⟨h',i',j',k'⟩ a b
    have e : t*(1:ℝ)+(1-t)*1=1 := by ring
    have r : t*(1/2)+(1-t)*(1/2)=1/2 := by ring
    exact ⟨by simpa only [r] using h.blend h' a b,by simpa only [e] using i.blend i' a b,
      by simpa only [e] using j.blend j' a b,by simpa only [e] using k.blend k' a b⟩

end
end Birrell.Nine
