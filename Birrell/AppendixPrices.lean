module

public import Birrell.PriceMaximum

/-! Comparison constructions in Appendix B. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open MeasureTheory Filter
variable {γ b a p q x : ℝ}

/-- The entire last table of Appendix B, with decimal entries interpreted
as rationals. The last lower and upper bounds coincide. -/
theorem appendix_price_table (hc : 4 ≤ Fintype.card ι) (hg : 0 ≤ γ) :
    A3 ι γ (19/20) ∈ Set.Icc (89527837/100000000) (895775/1000000) ∧
    A3 ι γ (9/8) ∈ Set.Icc (88884558/100000000) (88975/100000) ∧
    A3 ι γ (13/8) ∈ Set.Icc (87926584/100000000) (888238/1000000) ∧
    A3 ι γ 6 = 7/8 := by
  obtain ⟨u,v,w,_,z⟩ := A3_upper hc hg
  obtain ⟨a,c,d,e⟩ := example_prices
  refine ⟨⟨a.trans (A3_lower hc hg (by norm_num)
      (B7_attainment hc (by norm_num) (by norm_num))),u⟩,
    ⟨c.trans (A3_lower hc hg (by norm_num)
      (B8_attainment hc (by norm_num) (by norm_num))),v⟩,
    ⟨d.trans (A3_lower hc hg (by norm_num)
      (B8_attainment hc (by norm_num) (by norm_num))),z⟩,le_antisymm w ?_⟩
  have h := A3_lower hc hg (b := 6) (by norm_num)
    (B8_attainment hc (q := 0) le_rfl (by norm_num))
  rwa [e,mul_zero,sub_zero] at h

/-- Failure at the stated cost, witnessed by pure states with zero loss. -/
theorem shallow_intercept_fails (hc : 4 ≤ Fintype.card ι) (hg : 0 ≤ γ) :
    88975/100000 + 19/20*(44/1000) < Phi3 ι γ (44/1000) ∧
      88975/100000 < A3 ι γ (19/20) := by
  have h := Phi3_witness hg (B7_attainment hc (q := 44/1000) (by norm_num) (by norm_num))
  constructor
  · linarith only [h,example_prices.1]
  · linarith only [(appendix_price_table hc hg).1.1]

theorem Phi3_zero (hc : 4 ≤ Fintype.card ι) (hg : 0 ≤ γ) :
    Phi3 ι γ 0 = 7/8 := by
  have hl := Phi3_witness hg (B8_attainment hc (q := 0) le_rfl (by norm_num))
  rw [example_prices.2.2.2] at hl
  exact le_antisymm (by simpa using (Phi3_lines hc hg le_rfl).2.2.1) hl

/-- No sign condition on the proposed slope is necessary. -/
theorem Phi3_necessary_slope (hc : 4 ≤ Fintype.card ι) (hg : 0 ≤ γ)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, Phi3 ι γ x ≤ 7/8 + b*x) : 5/2 ≤ b := by
  apply necessary_slope
  intro q lo hi
  exact (Phi3_witness hg (B8_attainment hc lo hi)).trans (h q ⟨lo,by linarith⟩)

/-- The infimum over all admissible slopes is itself admissible.
No assertion that either endpoint of the interval is optimal is used. -/
theorem Phi3_slope_interval (hc : 4 ≤ Fintype.card ι) (hg : 0 ≤ γ) :
    ∃ b ∈ Set.Icc (5/2 : ℝ) 6,
      IsLeast {t : ℝ | ∀ x ∈ Set.Icc (0:ℝ) 1, Phi3 ι γ x ≤ 7/8+t*x} b := by
  let S := {t : ℝ | ∀ x ∈ Set.Icc (0:ℝ) 1, Phi3 ι γ x ≤ 7/8+t*x}
  have six : (6:ℝ) ∈ S := fun _ hx => (Phi3_lines hc hg hx.1).2.2.1
  have low : (5/2 : ℝ) ∈ lowerBounds S := fun _ h => Phi3_necessary_slope hc hg h
  have hb : BddBelow S := ⟨_,low⟩
  have hn : S.Nonempty := ⟨_,six⟩
  have mem : sInf S ∈ S := by
    intro x hx
    rcases hx.1.eq_or_lt with h|h
    · rw [← h,Phi3_zero hc hg,mul_zero,add_zero]
    · rw [add_comm,← sub_le_iff_le_add,← div_le_iff₀ h]
      exact le_csInf hn (fun t ht => (div_le_iff₀ h).mpr
        (sub_le_iff_le_add.mpr (by rw [add_comm]; exact ht x hx)))
  exact ⟨sInf S,⟨low mem,csInf_le hb six⟩,mem,fun _ h => csInf_le hb h⟩

end
end Birrell
