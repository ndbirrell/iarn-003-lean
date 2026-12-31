module

public import Birrell.StatDesign
public import Birrell.CalTest

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal Ten
noncomputable section

set_option maxHeartbeats 1600000

open MeasureTheory Five

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m v T g p : Ω → ℝ} {ℋ : MeasurableSpace Ω}

/-- The baseline uses a looser plane line in every ambient dimension. -/
theorem baseline_line (hn : 2 ≤ n) : PlaneLine n 0.4 0.782533 6.259 := by
  intro x hx
  exact (Nine.design3_line hn x hx).trans (by linarith only [hx.1])

/-! The loss vectors here are conditional branch means. They may exceed
the completed losses, since invalid outcomes can be charged more.
The score hypothesis uses the four-letter match normalisation.
The baseline qutrit coefficient uses the extra 0.001 in the price,
permitted because the recorded auxiliary loss is nonnegative. -/

theorem baseline3_null (hn : 3 ≤ n) (hist : ℋ ≤ mΩ)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Trial n 3 1 0.4 (m i) (v i) (T i) (g i) (p i))
    (cg : ∀ᵐ i ∂μ, μ[g | ℋ] i ≤ 0.000001) (cp : ∀ᵐ i ∂μ, μ[p | ℋ] i ≤ 0.0001)
    {loss : Ω → Fin 4 → ℝ}
    (score : ∀ᵐ i ∂μ, 1-loss i 0-1.6*loss i 1 ≤ μ[T | ℋ] i)
    (game : ∀ᵐ i ∂μ, μ[m | ℋ] i ≤ loss i 2) (aux : ∀ᵐ i ∂μ, μ[v | ℋ] i ≤ loss i 3)
    (nn : ∀ᵐ i ∂μ, 0 ≤ loss i 3)
    : ∀ᵐ i ∂μ, baseline3.threshold ≤ ∑ j, baseline3.weight j * loss i j := by
  have r : Regime 3 1 0.782533 6.259 (7/8-0.782533) :=
    Or.inr ⟨rfl,by norm_num,by norm_num [max_def]⟩
  have t := Ten.conditional (mΩ:=mΩ) (μ:=μ) hist rfl (by norm_num) (by norm_num) r
    (baseline_line (by omega)) (by norm_num : (0:ℝ)<0.1) (by norm_num : (0:ℝ)<0.2)
    im iv iT ig ip trial cg cp
  filter_upwards [t,score,game,aux,nn] with i h s u w z
  norm_num [baseline3,Fin.sum_univ_succ,A,B,C]
  unfold A B C at h
  linarith only [h,s,u,w,z]

theorem baseline8_null (hn : 8 ≤ n) (hist : ℋ ≤ mΩ)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Trial n 8 6 0.4 (m i) (v i) (T i) (g i) (p i))
    (cg : ∀ᵐ i ∂μ, μ[g | ℋ] i ≤ 0.000001) (cp : ∀ᵐ i ∂μ, μ[p | ℋ] i ≤ 0.000001)
    {loss : Ω → Fin 4 → ℝ}
    (score : ∀ᵐ i ∂μ, 1-loss i 0-1.6*loss i 1 ≤ μ[T | ℋ] i)
    (game : ∀ᵐ i ∂μ, μ[m | ℋ] i ≤ loss i 2) (aux : ∀ᵐ i ∂μ, μ[v | ℋ] i ≤ loss i 3)
    : ∀ᵐ i ∂μ, baseline8.threshold ≤ ∑ j, baseline8.weight j * loss i j := by
  have r : Regime 8 6 0.782533 6.259 (3*(1-0.782533)) :=
    Or.inl ⟨by decide,by norm_num,by norm_num⟩
  have t := Ten.conditional (mΩ:=mΩ) (μ:=μ) hist rfl (by norm_num) (by norm_num) r
    (baseline_line (by omega)) (by norm_num : (0:ℝ)<0.1) (by norm_num : (0:ℝ)<0.05)
    im iv iT ig ip trial cg cp
  filter_upwards [t,score,game,aux] with i h s u w
  norm_num [baseline8,Fin.sum_univ_succ,A,B,C]
  unfold A B C at h
  linarith only [h,s,u,w]

theorem revised8_null (hn : 8 ≤ n) (hist : ℋ ≤ mΩ)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Trial n 8 6 0.4 (m i) (v i) (T i) (g i) (p i))
    (cg : ∀ᵐ i ∂μ, μ[g | ℋ] i ≤ 0.000001) (cp : ∀ᵐ i ∂μ, μ[p | ℋ] i ≤ 0.000001)
    {loss : Ω → Fin 4 → ℝ}
    (score : ∀ᵐ i ∂μ, 1-loss i 0-1.6*loss i 1 ≤ μ[T | ℋ] i)
    (game : ∀ᵐ i ∂μ, μ[m | ℋ] i ≤ loss i 2) (aux : ∀ᵐ i ∂μ, μ[v | ℋ] i ≤ loss i 3)
    : ∀ᵐ i ∂μ, revised8.threshold ≤ ∑ j, revised8.weight j * loss i j := by
  have r : Regime 8 6 0.782595 4.057 (3*(1-0.782595)) :=
    Or.inl ⟨by decide,by norm_num,by norm_num⟩
  have t := Ten.conditional (mΩ:=mΩ) (μ:=μ) hist rfl (by norm_num) (by norm_num) r
    (Nine.design8_line (by omega)) (by norm_num : (0:ℝ)<0.09) (by norm_num : (0:ℝ)<0.043)
    im iv iT ig ip trial cg cp
  filter_upwards [t,score,game,aux] with i h s u w
  norm_num [revised8,Fin.sum_univ_succ,A,B,C]
  unfold A B C at h
  linarith only [h,s,u,w]

theorem revised_null (hn : 3 ≤ n) (hist : ℋ ≤ mΩ)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Trial n 3 1 0.4 (m i) (v i) (T i) (g i) (p i))
    (cg : ∀ᵐ i ∂μ, μ[g | ℋ] i ≤ 0.000001) (cp : ∀ᵐ i ∂μ, μ[p | ℋ] i ≤ 0.0001)
    {loss : Ω → Fin 4 → ℝ}
    (score : ∀ᵐ i ∂μ, 1-loss i 0-1.6*loss i 1 ≤ μ[T | ℋ] i)
    (game : ∀ᵐ i ∂μ, μ[m | ℋ] i ≤ loss i 2) (aux : ∀ᵐ i ∂μ, μ[v | ℋ] i ≤ loss i 3)
    : ∀ᵐ i ∂μ, revised.threshold ≤ ∑ j, revised.weight j * loss i j := by
  have r : Regime 3 1 0.782435 6.028 (7/8-0.782435) :=
    Or.inr ⟨rfl,by norm_num,by norm_num [max_def]⟩
  have t := Ten.conditional (mΩ:=mΩ) (μ:=μ) hist rfl (by norm_num) (by norm_num) r
    (Nine.design3_line (by omega)) (by norm_num : (0:ℝ)<0.12) (by norm_num : (0:ℝ)<0.18)
    im iv iT ig ip trial cg cp
  filter_upwards [t,score,game,aux] with i h s u w
  norm_num [revised,Fin.sum_univ_succ,A,B,C]
  unfold A B C at h
  linarith only [h,s,u,w]

theorem audited_null (hn : 3 ≤ n) (hist : ℋ ≤ mΩ)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Audited n 3 1 0.4 0.8 (m i) (v i) (T i) (g i) (p i))
    {loss : Ω → Fin 6 → ℝ}
    (score : ∀ᵐ i ∂μ, 1-loss i 0-1.6*loss i 1 ≤ μ[T | ℋ] i)
    (game : ∀ᵐ i ∂μ, μ[m | ℋ] i ≤ loss i 2) (aux : ∀ᵐ i ∂μ, μ[v | ℋ] i ≤ loss i 3)
    (ag : ∀ᵐ i ∂μ, μ[g | ℋ] i ≤ loss i 4) (ap : ∀ᵐ i ∂μ, μ[p | ℋ] i ≤ loss i 5)
    : ∀ᵐ i ∂μ, audited.threshold ≤ ∑ j, audited.weight j * loss i j := by
  have r : Regime 3 1 0.782435 6.028 (7/8-0.782435) :=
    Or.inr ⟨rfl,by norm_num,by norm_num [max_def]⟩
  have t := conditional_audit (mΩ:=mΩ) (μ:=μ) hist rfl (by norm_num) (by norm_num) r
    (Nine.design3_line (by omega)) (by norm_num : (0:ℝ)<0.15) (by norm_num : (0:ℝ)<0.2)
    (by norm_num : (0:ℝ)<0.8) (by norm_num) im iv iT ig ip trial
  filter_upwards [t,score,game,aux,ag,ap] with i h s u w y z
  norm_num [audited,Fin.sum_univ_succ,A,B,C]
  unfold B C at h
  linarith only [h,s,u,w,y,z]

end
end Birrell.Stat
