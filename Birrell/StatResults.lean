module

public import Birrell.StatInvalid
public import Birrell.StatDraw
public import Birrell.StatVille
public import Birrell.StatDesignNull
public import Birrell.StatDesignNumbers
public import Birrell.StatMarkov
public import Birrell.StatShort

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory Filter
noncomputable section

variable {n : ℕ} {P : Plan n} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {J : ℕ → Ω → Branch n} {X : ℕ → Ω → ℝ} {u : ℕ → Branch n → Ω → ℝ}

/-- Use the same recorded product for validity and power. The null
and alternative laws are deliberately separate hypotheses. -/
theorem Protocol.ever_reject (h : Protocol μ ℱ P J X u) {α : ℝ} (ha : 0 < α) :
    μ.real {ω | ∃ t, 1/α ≤ capital P J X t ω} ≤ α := h.validity ha

/-- The assumptions that suffice at the alternative for every table row. -/
inductive MarkovRow : {n : ℕ} → Plan n → ℕ → ℝ → Prop
  | base3 : MarkovRow baseline3 18000000 0.006911
  | base8 : MarkovRow baseline8 40000000 0.009636
  | rev3 : MarkovRow revised 13000000 0.017084
  | rev8 : MarkovRow revised8 20000000 0.019484
  | long3 : MarkovRow revised 14500000 0.005498
  | long8 : MarkovRow revised8 21500000 0.009417
  | audit : MarkovRow audited 23000000 0.005095

theorem MarkovRow.bound {N : ℕ} {b : ℝ} (row : MarkovRow P N b)
    (alt : PowerLaw μ P J X) : μ.real (survives P J X 0.00001 N) ≤ b := by
  refine (alt.markov (by norm_num) N).trans ?_
  cases row
  · exact baseline3_markov_18000000
  · exact baseline8_markov_40000000
  · exact revised_markov_13000000
  · exact revised8_markov_20000000
  · exact revised_markov_14500000
  · exact revised8_markov_21500000
  · exact audited_markov_23000000

end
end Birrell.Stat
