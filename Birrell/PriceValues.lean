module

public import Birrell.PriceCompact
public import Birrell.ComparisonSlope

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

/-- A random choice of feasible cost/score pairs, with only a mean
population constraint. One seed can encode both a component and a
presampled output map of its exclusion measurement. -/
def fitScores (ι : Type) [Fintype ι] [DecidableEq ι] (γ x : ℝ) : Set ℝ :=
  {s | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (p q : Ω → ℝ),
    IsProbabilityMeasure μ ∧ Integrable p μ ∧ Integrable q μ ∧
    (∀ᵐ ω ∂μ, (q ω,p ω) ∈ pricePoint γ '' priceDomain ι) ∧
    (∫ ω, q ω ∂μ) ≤ x ∧ (∫ ω, p ω ∂μ) = s}

def Phi3 (ι : Type) [Fintype ι] [DecidableEq ι] (γ x : ℝ) : ℝ :=
  sSup (fitScores ι γ x)

def priceSet (ι : Type) [Fintype ι] [DecidableEq ι] (γ b : ℝ) : Set ℝ :=
  (fun x => Phi3 ι γ x - b*x) '' Set.Icc (0:ℝ) 1

def A3 (ι : Type) [Fintype ι] [DecidableEq ι] (γ b : ℝ) : ℝ :=
  sSup (priceSet ι γ b)

/-- A physically attained (q,p) pair works for every penalty. -/
theorem ComparisonWitness.point (h : ComparisonWitness ι q p) (γ : ℝ) :
    (q,p) ∈ pricePoint γ '' priceDomain ι := by
  obtain ⟨ρ,D,hρ,hq,hp,hd,hz⟩ := h
  obtain ⟨P,hP,hr,e⟩ := hq.1
  obtain ⟨E,F,he,s⟩ := hp.1
  refine ⟨(ρ,P,E,F,D),⟨fun i => (hρ i).1,hP,hr,he,hd⟩,?_⟩
  simp [pricePoint,e,s,hz]

theorem single_score (h : (q,p) ∈ pricePoint γ '' priceDomain ι) (hx : q ≤ x) :
    p ∈ fitScores ι γ x := by
  refine ⟨ℝ,inferInstance,Measure.dirac (0:ℝ),fun _ => p,fun _ => q,inferInstance,
    integrable_const _,integrable_const _,Eventually.of_forall (fun _ => h),?_,?_⟩
  · simpa only [integral_const,probReal_univ,one_smul] using hx
  · simp

theorem fit_nonempty (hc : 4 ≤ Fintype.card ι) (γ : ℝ) (hx : 0 ≤ x) :
    (fitScores ι γ x).Nonempty :=
  ⟨_,single_score ((B8_attainment hc (q := 0) le_rfl (by norm_num)).point γ) hx⟩

theorem single_fit_lines (hg : 0 ≤ γ) {z : PriceData ι} (hz : z ∈ priceDomain ι) :
    FitLines (pricePoint γ z).2 (pricePoint γ z).1 := by
  obtain ⟨hr,hp,hrk,he,hd⟩ := hz
  apply FitLines.penalize _ (loss_nonneg hr hd) hg
  rw [paper_success_eq,show (pricePoint γ z).1 = paperCost z.2.1 z.1 from rfl,paper_cost_eq]
  exact appendix_bounds (mixed_reduced hr hp hrk.le he)

theorem price_transfer (hc : 4 ≤ Fintype.card ι) (hb : 0 ≤ b)
    (line : ∀ z ∈ priceDomain ι, (pricePoint γ z).2 - b * (pricePoint γ z).1 ≤ a)
    (hx : 0 ≤ x) : Phi3 ι γ x - b*x ≤ a := by
  rw [sub_le_iff_le_add]
  apply csSup_le (fit_nonempty hc γ hx)
  rintro s ⟨Ω,m,μ,f,g,hμ,hf,hg,ha,hq,rfl⟩
  have bound : ∀ᵐ ω ∂μ, f ω ≤ a + b*g ω := by
    filter_upwards [ha] with ω h
    obtain ⟨z,hz,he⟩ := h
    have hs := line z hz
    rw [he] at hs
    exact sub_le_iff_le_add.mp hs
  exact (mean_affine hf hg bound).trans (by gcongr)

theorem fit_bounded (ι : Type) [Fintype ι] [DecidableEq ι] (hg : 0 ≤ γ) (x : ℝ) :
    BddAbove (fitScores ι γ x) := by
  refine ⟨7/8 + 6*x,?_⟩
  rintro _ ⟨Ω,m,μ,f,g,hμ,hf,hg',ha,hq,rfl⟩
  have bound : ∀ᵐ ω ∂μ, f ω ≤ 7/8 + 6*g ω := by
    filter_upwards [ha] with ω h
    obtain ⟨z,hz,he⟩ := h
    have hs := (single_fit_lines hg hz).2.2.1
    rw [he] at hs
    exact hs
  exact (mean_affine hf hg' bound).trans (by gcongr)

theorem Phi3_witness (hg : 0 ≤ γ)
    (h : ComparisonWitness ι q p) : p ≤ Phi3 ι γ q :=
  le_csSup (fit_bounded ι hg q) (single_score (h.point γ) le_rfl)

theorem Phi3_lines (hc : 4 ≤ Fintype.card ι) (hg : 0 ≤ γ) (hx : 0 ≤ x) :
    FitLines (Phi3 ι γ x) x := by
  have lift (c t : ℝ) (ht : 0 ≤ t)
      (h : ∀ p q, FitLines p q → p ≤ c + t*q) : Phi3 ι γ x ≤ c + t*x := by
    apply sub_le_iff_le_add.mp
    exact price_transfer hc ht (fun z hz =>
      sub_le_iff_le_add.mpr (h _ _ (single_fit_lines hg hz))) hx
  exact ⟨lift _ _ (by norm_num) (fun _ _ h => h.1),
    lift _ _ (by norm_num) (fun _ _ h => h.2.1),
    lift _ _ (by norm_num) (fun _ _ h => h.2.2.1),
    lift _ _ (by norm_num) (fun _ _ h => h.2.2.2.1),
    lift _ _ (by norm_num) (fun _ _ h => h.2.2.2.2)⟩

end
end Birrell
