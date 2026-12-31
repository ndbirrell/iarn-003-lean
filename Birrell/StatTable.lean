module

public import Birrell.StatRows
public import Birrell.StatStandard

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory Filter
noncomputable section

/-- The three columns of the upper-bound table. The final two columns
are the endpoint and general bounded-loss limits in that order. -/
inductive UpperRow : {n : ℕ} → Plan n → ℕ → ℝ → ℝ → ℝ → Prop
  | base3 : UpperRow baseline3 18000000 0.006911 0.001058 0.001814
  | base8 : UpperRow baseline8 40000000 0.009636 0.001499 0.002572
  | rev3 : UpperRow revised 13000000 0.017084 0.002768 0.004721
  | rev8 : UpperRow revised8 20000000 0.019484 0.003135 0.005384
  | long3 : UpperRow revised 14500000 0.005498 0.000844 0.001439
  | long8 : UpperRow revised8 21500000 0.009417 0.001462 0.002510
  | audit : UpperRow audited 23000000 0.005095 0.000976 0.001623

variable {n N m : ℕ} {P : Plan n} {M E B : ℝ} {Φ : ℝ → ℝ}

theorem UpperRow.design (row : UpperRow P N M E B) :
    P.Valid ∧ (∀ j, P.target j ∈ Set.Icc (0:ℝ) 1) := by
  have h : P.Valid ∧ (∀ j, P.target j ∈ Set.Ioo (0:ℝ) 1) := by
    cases row
    · exact ⟨baseline3_valid,baseline3_checks.2.2⟩
    · exact ⟨baseline8_valid,baseline8_checks.2.2⟩
    · exact ⟨revised_valid,revised_checks.2.2⟩
    · exact ⟨revised8_valid,revised8_checks.2.2⟩
    · exact ⟨revised_valid,revised_checks.2.2⟩
    · exact ⟨revised8_valid,revised8_checks.2.2⟩
    · exact ⟨audited_valid,audited_checks.2.2⟩
  exact ⟨h.1,fun j => Set.Ioo_subset_Icc_self (h.2 j)⟩

/-- All 21 outward comparisons, including strict comparisons to
the Markov column, have no probability approximation hypothesis. -/
theorem UpperRow.numbers (row : UpperRow P N M E B) :
    markovScale (endpointMass P) (endpointG P) 0.00001 N < M ∧
    RefinedCertificate (endpointMass P) (endpointG P) N E B := by
  cases row
  · exact ⟨baseline3_markov_18000000_tight.trans_lt (by norm_num),baseline3_refined_18000000⟩
  · exact ⟨baseline8_markov_40000000_tight.trans_lt (by norm_num),baseline8_refined_40000000⟩
  · exact ⟨revised_markov_13000000_tight.trans_lt (by norm_num),revised_refined_13000000⟩
  · exact ⟨revised8_markov_20000000_tight.trans_lt (by norm_num),revised8_refined_20000000⟩
  · exact ⟨revised_markov_14500000_tight.trans_lt (by norm_num),revised_refined_14500000⟩
  · exact ⟨revised8_markov_21500000_tight.trans_lt (by norm_num),revised8_refined_21500000⟩
  · exact ⟨audited_markov_23000000_tight.trans_lt (by norm_num),audited_refined_23000000⟩

theorem UpperRow.endpoint (row : UpperRow P N M E B) (norm : NormalRef Φ)
    (be : BerryEstimate (tilt (endpointMass P) (endpointG P) (1/2)) (endpointG P) N Φ) :
    miss (endpointMass P) (endpointG P) (1/0.00001) N < E :=
  row.numbers.2.endpoint_miss (endpoint_nn row.design.1 row.design.2)
    (endpoint_sum row.design.1) (endpoint_pos row.design.1) norm be

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : ℕ → Ω → Fin (n+1)} {X : ℕ → Ω → ℝ}

theorem UpperRow.markov (row : UpperRow P N M E B)
    (alt : PowerLaw μ P J X) : μ.real (survives P J X 0.00001 N) < M :=
  (alt.markov (by norm_num) N).trans_lt row.numbers.1

theorem UpperRow.bounded (row : UpperRow P N M E B) (norm : NormalRef Φ)
    (be : BerryEstimate (tilt (endpointMass P) (endpointG P) (1/2)) (endpointG P) N Φ)
    (alt : PowerLaw μ P J X) : μ.real (survives P J X 0.00001 N) < B :=
  row.numbers.2.bounded_miss norm be alt
end

/-- Compare the reported guarantees, without interpreting upper
bounds as orderings of the actual first-passage probabilities. -/
theorem reported_comparisons :
    ((0.001058:ℝ) < 0.002768 ∧ (0.001814:ℝ) < 0.004721 ∧ (0.004721:ℝ) < 0.006911) ∧
    ((0.001499:ℝ) < 0.003135 ∧ (0.002572:ℝ) < 0.005384 ∧ (0.005384:ℝ) < 0.009636) := by
  norm_num

/-- The shortened-run certificates include the 60 percent horizons,
the lower bound on the log margin and the final rational subtractions. -/
theorem shortened_numbers :
    (5*10800000 = 3*18000000 ∧ 5*24000000 = 3*40000000) ∧
    ShortCertificate (endpointMass baseline3) (endpointG baseline3) 10800000
      0.01881 0.00226947 0.00599215 ∧
    ShortCertificate (endpointMass baseline8) (endpointG baseline8) 24000000
      0.42234 0.00209217 0.00551657 ∧
    (0.01333:ℝ) < 0.0215963 - 0.00226947 - 0.00599215 ∧
    (0.01398:ℝ) < 0.0215963 - 0.00209217 - 0.00551657 := by
  exact ⟨by norm_num,baseline3_short_certificate,baseline8_short_certificate,
    by norm_num, by norm_num⟩

theorem baseline3_short_miss (norm : NormalRef Φ)
    (be : BerryEstimate (endpointMass baseline3) (endpointG baseline3) 10800000 Φ)
    (hm : m ≤ 10800000) :
    0.01333 < miss (endpointMass baseline3) (endpointG baseline3) (1/0.00001) m := by
  obtain ⟨v,t⟩ := UpperRow.base3.design
  exact shortened_numbers.2.2.2.1.trans
    (baseline3_short_certificate.miss_lower (endpoint_nn v t)
      (endpoint_sum v) (endpoint_pos v) norm be (by norm_num) hm)

theorem baseline8_short_miss (norm : NormalRef Φ)
    (be : BerryEstimate (endpointMass baseline8) (endpointG baseline8) 24000000 Φ)
    (hm : m ≤ 24000000) :
    0.01398 < miss (endpointMass baseline8) (endpointG baseline8) (1/0.00001) m := by
  obtain ⟨v,t⟩ := UpperRow.base8.design
  exact shortened_numbers.2.2.2.2.trans
    (baseline8_short_certificate.miss_lower (endpoint_nn v t)
      (endpoint_sum v) (endpoint_pos v) norm be (by norm_num) hm)

end
end Birrell.Stat
