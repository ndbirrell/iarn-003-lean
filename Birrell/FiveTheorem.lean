module

public import Birrell.FiveUniform

@[expose] public section
set_option autoImplicit false
namespace Birrell.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {γ a b c : ℝ}

/-- The slope of the game alarm term is unrestricted here. It cannot
change the price forced by a point at zero game alarms. -/
theorem four_necessary (dim : d = D+2) (hd : 4 ≤ d)
    (v : Valid (game d γ) (uniform D) a b c) :
    (1-a)*D/2 ≤ c := by
  have u : 1 ≤ a+b*0+c*(2/(D:ℝ)) := v _ (four_monitored γ dim hd)
  have nd : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  rw [mul_zero,add_zero,← mul_div_assoc] at u
  have r := (le_div_iff₀ nd).mp (show 1-a ≤ c*2/(D:ℝ) by linarith)
  linarith only [r]

theorem three_necessary (v : Valid (game 3 γ) (uniform 1) a b c) :
    7/8-a ≤ c := by
  have u : 7/8 ≤ a+b*0+c*1 := v _ (three_monitored γ)
  linarith only [u]

/-- All coefficients possible at a fixed intercept, allowing even
arbitrary changes to the game alarm slope. -/
def atIntercept (d D : ℕ) (γ a : ℝ) : Set ℝ :=
  {c | ∃ b : ℝ, Valid (game d γ) (uniform D) a b c}

/-- Paper 2, Theorem 5. The same fixed-dimensional four-state game
defines the plane line and the monitored problem. Each displayed
coefficient is attained at the proposed slope and least at its intercept. -/
theorem theorem5 (dim : d = D+2) (hg : 0 < γ) (hb : 0 ≤ b)
    (h : PlaneLine d γ a b) :
    (4 ≤ d → a < 1 → 19/20 ≤ b →
      Valid (game d γ) (uniform D) a b ((1-a)*D/2) ∧
      IsLeast (atIntercept d D γ a) ((1-a)*D/2)) ∧
    (d = 3 → a ≤ 7/8 →
      Valid (game d γ) (uniform D) a b (7/8-a) ∧
      IsLeast (atIntercept d D γ a) (7/8-a)) := by
  constructor
  · intro hd ha l
    have v := uniform_many dim hd hg.le ha l h
    refine ⟨v,⟨b,v⟩,?_⟩
    rintro c ⟨_,w⟩
    exact four_necessary dim hd w
  · intro hd ha
    have eq : D = 1 := by omega
    subst D
    subst d
    have v := uniform_three hg.le ha hb h
    refine ⟨v,⟨b,v⟩,?_⟩
    rintro c ⟨_,w⟩
    exact three_necessary w

end
end Birrell.Five
