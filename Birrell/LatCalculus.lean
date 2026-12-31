module

public import Birrell.LatCalcOpt
public import Birrell.LatCalcShape
public import Birrell.LatCalcNumeric

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
noncomputable section


/-- Unique interior maximizer in the loss-amplitude coordinate.
The last inequality retains the quadratic separation from its value. -/
theorem J_maximizer {γ : ℝ} (hg : 0 < γ) :
    ∃ a : ℝ, 0 < a ∧ a < umax ∧ slope a = 2*γ*a ∧
      HasDerivAt J (2*γ*a) a ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1/3 → win t ≤ J a + 2*γ*a*(u t-a)) ∧
      ∀ b : ℝ, 0 ≤ b → b ≤ umax →
        (J b - γ*b^2) + γ*(b-a)^2 ≤ J a - γ*a^2 := by
  obtain ⟨a,h,l,e⟩ := stationary hg
  have f := J_deriv h.le l.le
  rw [e] at f
  have j (t : ℝ) (ht : 0 ≤ t) (hl : t ≤ 1/3) :
      win t ≤ J a + 2*γ*a*(u t-a) := by
    rw [← e]
    exact tangent h.le l.le ht hl
  refine ⟨a,h,l,e,f,j,?_⟩
  intro b hb hbl
  obtain ⟨p,q⟩ := lat_range hb hbl
  have k := j (lat b) p q
  rw [u_lat hb hbl] at k
  change J b - γ*b^2 + γ*(b-a)^2 ≤ _
  change J b ≤ _ at k
  linarith only [k]

theorem maximizer_stationary {γ z : ℝ} (hg : 0 < γ) (hz : 0 ≤ z) (hl : z ≤ 1/3)
    (hmax : ∀ t : ℝ, 0 ≤ t → t ≤ 1/3 → payoff γ t ≤ payoff γ z) :
    0 < u z ∧ u z < umax ∧ slope (u z) = 2*γ*u z ∧ HasDerivAt J (2*γ*u z) (u z) := by
  obtain ⟨a,h,l,e,f,_,k⟩ := J_maximizer hg
  obtain ⟨p,q⟩ := lat_range h.le l.le
  have c := hmax (lat a) p q
  rw [payoff_eq γ p q,payoff_eq γ hz hl,u_lat h.le l.le] at c
  obtain ⟨r,s⟩ := u_range hz hl
  have b := k (u z) r s
  rw [J_u hz hl] at b
  have ha : u z = a := by
    by_contra ne
    rw [J] at b
    linarith only [c,b,mul_pos hg (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
  rw [ha]
  exact ⟨h,l,e,f⟩

end
end Birrell.Lat
