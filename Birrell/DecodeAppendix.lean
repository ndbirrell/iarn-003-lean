module

public import Birrell.DecodeMixed
public import Birrell.DecodeIntegral
public import Birrell.CWitness
public import Birrell.CWitnessSlope

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open MeasureTheory Filter

/-- Coordinates are mean leakage and penalized success. At penalty zero this
includes every binary strategy admitting the auxiliary exclusion measurement. -/
def Point (γ : ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ (d : ℕ) (ρ : Fin 4 → M d d) (P : M d d) (E F : Fin 3 → M d d) (L : Fin 4 → M d d),
    (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
    (∀ j, BinaryEffects (E j) (F j)) ∧ NullExclusion L ∧
    z = (paperCost P ρ,paperSuccess ρ E F - γ * matchLoss ρ L)

theorem binary_line {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    {d : ℕ} {ρ : Fin 4 → M d d} {P : M d d} {E F : Fin 3 → M d d}
    (hρ : ∀ i, Density (ρ i)) (hp : IsStarProjection P) (hr : P.rank = 2)
    (he : ∀ j, BinaryEffects (E j) (F j)) :
    12*C e*(paperSuccess ρ E F-R e) ≤ 8*(1-2*e)*(paperCost P ρ-e) := by
  have h := (mixed_margin lo hi hp hr.le (fun j => (he j).observable) hρ (fun _ => C e)).1
  have tr (i) : (withPrior ρ i).trace = 1/4 := by
    rw [withPrior,trace_smul,(hρ i).2,smul_eq_mul,mul_one]
  rw [paper_cost_eq,paper_success_eq,binarySuccess,born_formula tr (fun j => (he j).2.2),R]
  simp only [margin,response,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum] at h
  push_cast at h
  nlinarith [C_sq lo hi]

theorem AppendixC_binary {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p c : Ω → ℝ} {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (ip : Integrable p μ) (ic : Integrable c μ) (hc : (∫ w,c w ∂μ) ≤ e)
    (h : ∀ᵐ w ∂μ, 12*C e*(p w-R e) ≤ 8*(1-2*e)*(c w-e)) :
    (∫ w,p w ∂μ) ≤ R e := by
  have b := integral_mono_ae ((ip.sub (integrable_const (R e))).const_mul (12*C e))
    ((ic.sub (integrable_const e)).const_mul (8*(1-2*e))) h
  simp only [Pi.sub_apply,integral_const_mul,integral_sub ip (integrable_const _),
    integral_sub ic (integrable_const _),integral_const,probReal_univ,one_smul] at b
  have pos : 0 < C e := Real.sqrt_pos.mpr (by unfold S; nlinarith)
  apply le_of_mul_le_mul_left _ pos
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 8*(1-2*e) by linarith) (sub_nonpos.mpr hc)]

/-- Shared randomness is represented by its distribution on cost-score pairs. -/
def scores (γ e : ℝ) : Set ℝ :=
  {r | ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
    Integrable Prod.fst μ ∧ Integrable Prod.snd μ ∧ (∀ᵐ z ∂μ, Point γ z) ∧
    (∫ z,z.1 ∂μ) ≤ e ∧ r = ∫ z,z.2 ∂μ}

theorem scores_bound {γ e r : ℝ} (hg : 0 ≤ γ) (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (hr : r ∈ scores γ e) : r ≤ R e := by
  obtain ⟨μ,hμ,ic,ip,h,hc,rfl⟩ := hr
  apply AppendixC_binary lo hi ip ic hc
  filter_upwards [h] with z hz
  obtain ⟨d,ρ,P,E,F,L,hρ,hp,hr,he,hl,rfl⟩ := hz
  dsimp
  refine le_trans ?_ (binary_line lo hi hρ hp hr he)
  exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hg (loss_nonneg hρ hl)]) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

theorem AppendixC {γ y b : ℝ} (hg : 0 ≤ γ) (hl : 0 ≤ y) (hh : y ≤ 21/1000)
    (support : ∀ x ∈ Set.Icc (0:ℝ) 1, sSup (scores γ x) ≤ sSup (scores γ y) + b*(x-y)) :
    19/20 < b := by
  apply AppendixC_secant (Φ:=fun x => sSup (scores γ x)) hl hh _ _ support
  · by_cases n : (scores γ y).Nonempty
    · exact csSup_le n fun _ => scores_bound hg hl (by linarith)
    rw [Set.not_nonempty_iff_eq_empty.mp n,Real.sSup_empty]
    unfold R C
    positivity
  · obtain ⟨ρ,P,E,F,L,hρ,hp,hr,hc,he,hs,hl,hz⟩ := AppendixC_witness
    refine hs.trans (le_csSup ⟨R eStar,fun _ => scores_bound hg (by unfold eStar;norm_num)
      (by unfold eStar;norm_num)⟩ ?_)
    let z := (eStar,paperSuccess ρ E F)
    have pt : Point γ z := ⟨4,ρ,P,E,F,L,hρ,hp,hr,he,hl,by simp [hc,hz,z]⟩
    refine ⟨Measure.dirac z,inferInstance,integrable_dirac (by simp),integrable_dirac (by simp),?_,?_,?_⟩ <;>
      simp [z]
    exact pt

end
end Birrell.Decode
