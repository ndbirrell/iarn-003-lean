module

public import Birrell.EightExample
public import Birrell.EightRestricted
public import Birrell.EightTheorem

@[expose] public section
set_option autoImplicit false
namespace Birrell.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {γ : ℝ}

/-- At adjusted budget 2/5 the fixed-dimensional Appendix C ceiling
already gives a smaller bound than the one needed in the manuscript. -/
theorem example_plane_bound (hg : 0 ≤ γ) :
    twoValue 4 γ (1/2) (2/5) ≤ 3/4+Real.sqrt (73/75)/4 ∧
    3/4+Real.sqrt (73/75)/4 < 996645/1000000 ∧
    3/4+Real.sqrt (73/75)/4 < 3/4+Real.sqrt (44/45)/4 ∧
    3/4+Real.sqrt (44/45)/4 < 997207/1000000 := by
  have l := phi_ceiling (d := 4) (by decide) hg (x := 2/5) (by norm_num) (by norm_num)
  have s : Decode.S (2/5)/3 = 73/75 := by norm_num [Decode.S]
  rw [Decode.R,Decode.C,s] at l
  have r : Real.sqrt (73/75) < 98658/100000 := by rw [Real.sqrt_lt] <;> norm_num
  have t : Real.sqrt (44/45) < 988828/1000000 := by rw [Real.sqrt_lt] <;> norm_num
  have u : Real.sqrt (73/75) < Real.sqrt (44/45) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold twoValue
  exact ⟨by linarith only [l],by linarith only [r],by linarith only [u],by linarith only [t]⟩

theorem example_restricted (hg : 0 ≤ γ) :
    IsGreatest (noThreeScores 4 2 γ (1/5) (1/2)) (twoValue 4 γ (1/2) (2/5)) :=
  restricted_maximum rfl (by decide) hg (by norm_num [Set.mem_Ico]) (by norm_num)
    (by norm_num [Set.mem_Icc]) (by norm_num)

/-- In this four-dimensional example the gap between the unrestricted
optimum and every rank-two/rank-four mixture exceeds 0.0009617. -/
theorem example_gap (hg : 0 ≤ γ) :
    9617/10000000 <
      optimum (game 4 γ) (uniform 2) (1/5) (1/2) - twoValue 4 γ (1/2) (2/5) := by
  have l := attainable (by decide) (uniform_prior (by decide)) (by norm_num) (by norm_num)
    (middle_example γ) le_rfl le_rfl
  obtain ⟨b,c,_⟩ := example_plane_bound hg
  linarith only [b,c,example_lower,l]

/-- The claimed reduction cannot hold on the entire budget range.
Every maximizing rank lottery in Theorem 1 assigns positive weight to
rank three for these uniform priors and every positive penalty. -/
theorem rank_three_necessary (hg : 0 < γ) {w x : Fin 3 → ℝ}
    (ha : Admissible (uniform 2) (1/5) (1/2) w x)
    (he : optimum (game 4 γ) (uniform 2) (1/5) (1/2) =
      ∑ t : Fin 3, w t * Phi (game 4 γ) (2+t.val) (x t)) :
    0 < w 1 := by
  by_contra! h
  have z := le_antisymm h (ha.1.1 1)
  have m : optimum (game 4 γ) (uniform 2) (1/5) (1/2) ∈ noThreeScores 4 2 γ (1/5) (1/2) := by
    refine ⟨w,x,ha,?_,he⟩
    intro t ht
    rwa [show t = 1 from Fin.ext ht]
  linarith only [(example_restricted hg.le).2 m,example_gap hg.le]

end
end Birrell.Eight
