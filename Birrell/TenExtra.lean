module

public import Birrell.NineResults

@[expose] public section
set_option autoImplicit false
namespace Birrell.Ten
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- One extra physical direction suffices for the qutrit trine and
orthogonal fourth letter, with every auxiliary identified perfectly.
The same detector works for both classes in a single component. -/
theorem extra_direction {n D : ℕ} (dim : n = D+3) (pos : 0 < D) :
    Nine.Play n D 0 0 (7/8) 0 := by
  obtain ⟨ρ,E,F,L,hρ,he,hs,hl,ht,z,_,hm⟩ := qutrit_attainment
  have hn : NullExclusion L := ⟨hl,ht,2,z⟩
  have hz : matchLoss ρ L = 0 := by rw [matchLoss,← Complex.re_sum,hm]; rfl
  obtain ⟨τ,P,A,B,R,hτ,hP,rank,hb,hR,c,l,s⟩ :=
    Lat.Trine.pad_game (d:=n) (k:=3) (P:=1) (by omega) hρ (.one _) (by simp) he hn
  obtain ⟨H,σ,g,w,_⟩ := pass_projector (t:=(0 : Fin (D+1))) (by omega)
    (uniform_prior pos) hP (by simp; omega)
  exact Nine.play_of_trial ⟨τ,A,B,R,P,H,σ,hτ,hb,hR,g,by
    rw [c,full_cost hρ,w,missed_zero,l,hz,s,hs]⟩

end
end Birrell.Ten
