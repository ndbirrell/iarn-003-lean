module

public import Birrell.SixPrior
public import Birrell.ComparisonFamilies

@[expose] public section
set_option autoImplicit false
namespace Birrell.Eight
open Monitor Five
noncomputable section

/-- The equal-overlap family at rank-three cost 1/5 has zero match loss.
Identifying one of two uniform auxiliary labels realizes the required
triple for every penalty. -/
theorem middle_example (γ : ℝ) :
    ((1:ℝ)/5,1/2,equalOverlap (1/5)) ∈ observed (game 4 γ) (uniform 2) := by
  obtain ⟨ρ,L,hρ,⟨⟨P,hp,hr,hc⟩,_⟩,⟨⟨E,F,he,hs⟩,_⟩,hl,hz⟩ :=
    B7_attainment (ι := Fin 4) (by simp) (q := 1/5) (by norm_num) (by norm_num)
  have pt : ((1:ℝ)/5,equalOverlap (1/5)) ∈ rankPairs (game 4 γ) 3 :=
    subset_convexHull ℝ _ (singleRank_iff.mpr
      ⟨ρ,P,E,F,L,fun i => (hρ i).1,hp,hr,he,hl,by rw [hc,hs,hz,mul_zero,sub_zero]⟩)
  simpa [Six.low,uniform] using
    Six.pass_three (D := 2) rfl (uniform_prior (by decide)) le_rfl pt

theorem example_score :
    equalOverlap (1/5) = 1/2+4/15+Real.sqrt (4/75) := by
  norm_num [equalOverlap]

theorem example_lower : 9976067/10000000 < equalOverlap (1/5) := by
  rw [example_score,← sub_lt_iff_lt_add']
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

end
end Birrell.Eight
