module

public import Birrell.PriceValues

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

/-- Compactness is needed only before mixing. At a nonnegative slope a
single maximising component achieves the price, and at its own leakage
it also attains the value function. -/
theorem price_attained (hc : 4 ≤ Fintype.card ι) (hg : 0 ≤ γ) (hb : 0 ≤ b) :
    ∃ z ∈ priceDomain ι, (pricePoint γ z).2 = Phi3 ι γ (pricePoint γ z).1 ∧
      IsGreatest (priceSet ι γ b) ((pricePoint γ z).2 - b*(pricePoint γ z).1) := by
  let f := fun z : PriceData ι => (pricePoint γ z).2 - b*(pricePoint γ z).1
  have cont : Continuous f := (continuous_price_point γ).snd.sub
    (continuous_const.mul (continuous_price_point γ).fst)
  obtain ⟨w,hw,_⟩ := (B8_attainment hc (q := 0) le_rfl (by norm_num)).point γ
  obtain ⟨z,hz,hmax⟩ := (compact_price_domain ι).exists_isMaxOn ⟨w,hw⟩ cont.continuousOn
  have bound (x : ℝ) (hx : 0 ≤ x) : Phi3 ι γ x - b*x ≤ f z :=
    price_transfer hc hb (fun _ hw' => hmax hw') hx
  have hq : (pricePoint γ z).1 ∈ Set.Icc (0:ℝ) 1 :=
    cost_mem_unit hz.1 hz.2.1
  have hs : (pricePoint γ z).2 = Phi3 ι γ (pricePoint γ z).1 := by
    apply le_antisymm
    · exact le_csSup (fit_bounded ι hg _) (single_score ⟨z,hz,rfl⟩ le_rfl)
    · have hh := bound _ hq.1
      unfold f at hh
      linarith
  refine ⟨z,hz,hs,⟨_,hq,by rw [hs]⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact bound x hx.1

theorem A3_maximum (hc : 4 ≤ Fintype.card ι) (hg : 0 ≤ γ) (hb : 0 ≤ b) :
    IsGreatest (priceSet ι γ b) (A3 ι γ b) := by
  obtain ⟨_,_,_,h⟩ := price_attained hc hg hb
  rwa [A3,h.csSup_eq]

theorem A3_line_iff (hc : 4 ≤ Fintype.card ι) (hg : 0 ≤ γ) (hb : 0 ≤ b) :
    A3 ι γ b ≤ a ↔ ∀ x ∈ Set.Icc (0:ℝ) 1, Phi3 ι γ x ≤ a + b*x := by
  have h := A3_maximum hc hg hb
  constructor
  · intro ha x hx
    exact sub_le_iff_le_add.mp ((h.2 ⟨x,hx,rfl⟩).trans ha)
  · intro hl
    obtain ⟨x,hx,he⟩ := h.1
    rw [← he]
    exact sub_le_iff_le_add.mpr (hl x hx)

theorem A3_lower (hc : 4 ≤ Fintype.card ι) (hg : 0 ≤ γ) (hb : 0 ≤ b)
    (h : ComparisonWitness ι q p) : p - b*q ≤ A3 ι γ b := by
  have hq : q ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨ρ,_,hr,hq',_⟩ := h
    obtain ⟨P,hP,_,rfl⟩ := hq'.1
    exact cost_mem_unit (fun i => (hr i).1) hP
  exact (sub_le_sub (Phi3_witness hg h) (le_refl (b*q))).trans
    ((A3_maximum hc hg hb).2 ⟨q,hq,rfl⟩)

theorem A3_upper (hc : 4 ≤ Fintype.card ι) (hg : 0 ≤ γ) :
    A3 ι γ (19/20) ≤ 895775/1000000 ∧ A3 ι γ (9/8) ≤ 88975/100000 ∧
    A3 ι γ 6 ≤ 7/8 ∧ A3 ι γ (13/8) ≤ 88975/100000 ∧ A3 ι γ (13/8) ≤ 888238/1000000 := by
  have h (x) (hx : x ∈ Set.Icc (0:ℝ) 1) := Phi3_lines hc hg hx.1
  exact ⟨(A3_line_iff hc hg (by norm_num)).mpr (fun x hx => (h x hx).1),
    (A3_line_iff hc hg (by norm_num)).mpr (fun x hx => (h x hx).2.1),
    (A3_line_iff hc hg (by norm_num)).mpr (fun x hx => (h x hx).2.2.1),
    (A3_line_iff hc hg (by norm_num)).mpr (fun x hx => (h x hx).2.2.2.1),
    (A3_line_iff hc hg (by norm_num)).mpr (fun x hx => (h x hx).2.2.2.2)⟩

end
end Birrell
