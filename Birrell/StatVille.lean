module

public import Birrell.StatCapital
public import Mathlib.Probability.Martingale.OptionalStopping

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory Filter
noncomputable section
variable {n : ℕ} {P : Plan n}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]


variable {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ}

def crossed (Y : ℕ → Ω → ℝ) (b : ℝ) (N : ℕ) : Set Ω := {ω | ∃ t ≤ N, b ≤ Y t ω}

def firstBy (Y : ℕ → Ω → ℝ) (b : ℝ) (N : ℕ) (ω : Ω) : WithTop ℕ :=
  ((Y · ω).hittingBtwn (Set.Ici b) 0 N : ℕ)

/-- Optional stopping at the first crossing capped at N, including
the last observation and paths that cross and subsequently fall back. -/
theorem stopped_sandwich (s : Supermartingale Y ℱ μ) (start : ∀ ω, Y 0 ω = 1)
    (nn : ∀ t ω, 0 ≤ Y t ω) (b : ℝ) (N : ℕ) :
    b * μ.real (crossed Y b N) ≤ ∫ ω, stoppedValue Y (firstBy Y b N) ω ∂μ ∧
    (∫ ω, stoppedValue Y (firstBy Y b N) ω ∂μ) ≤ 1 := by
  have st : IsStoppingTime ℱ (firstBy Y b N) :=
    s.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have bd : ∀ ω, firstBy Y b N ω ≤ N := by
    intro ω
    unfold firstBy
    exact_mod_cast (Y · ω).hittingBtwn_le (Set.Ici b) 0 N
  have im := s.neg.integrable_stoppedValue st bd
  have en : stoppedValue (-Y) (firstBy Y b N) = -stoppedValue Y (firstBy Y b N) := rfl
  rw [en,integrable_neg_iff] at im
  constructor
  · have mc : MeasurableSet (crossed Y b N) := by
      have e : crossed Y b N = ⋃ t ∈ Finset.range (N+1), {ω | b ≤ Y t ω} := by
        ext ω
        simp [crossed]
      rw [e]
      exact MeasurableSet.biUnion (Finset.countable_toSet (Finset.range (N+1))) fun i _ =>
        measurableSet_le measurable_const ((s.stronglyAdapted i).measurable.le (ℱ.le i))
    have hi : Integrable ((crossed Y b N).indicator (fun _ => b)) μ :=
      (integrable_const b).indicator mc
    rw [mul_comm b,← smul_eq_mul,← setIntegral_const, ← integral_indicator mc]
    apply integral_mono hi im
    intro ω
    by_cases h : ω ∈ crossed Y b N
    · rw [Set.indicator_of_mem h]
      obtain ⟨t,le,e⟩ := h
      exact stoppedValue_hittingBtwn_mem (u:=Y) (s:=Set.Ici b)
        (ω:=ω) (n:=0) (m:=N) ⟨t,⟨Nat.zero_le _,le⟩,e⟩
    · rw [Set.indicator_of_notMem h]
      exact nn _ _
  · have h := s.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) st
      (fun ω => by simp [firstBy]) bd
    rw [stoppedValue_const,en] at h
    have e : (-Y) 0 = fun _ => (-1:ℝ) := funext fun ω => congrArg Neg.neg (start ω)
    rw [e] at h
    simpa [Pi.neg_apply, integral_neg] using h

/-- Ville's inequality over all natural times on a probability space. -/
theorem anytime (s : Supermartingale Y ℱ μ) (start : ∀ ω, Y 0 ω = 1)
    (nn : ∀ t ω, 0 ≤ Y t ω) {α : ℝ} (ha : 0 < α) :
    μ.real {ω | ∃ t, 1/α ≤ Y t ω} ≤ α := by
  have le (N : ℕ) : μ (crossed Y (1/α) N) ≤ ENNReal.ofReal α := by
    have e := stopped_sandwich s start nn (1/α) N
    have h := e.1.trans e.2
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ ha,one_mul] at h
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ha.le).mpr h
  have m : Monotone (crossed Y (1/α)) := by
    rintro i j hij ω ⟨t,ht,k⟩
    exact ⟨t,ht.trans hij,k⟩
  have e : {ω | ∃ t, 1/α ≤ Y t ω} = ⋃ N, crossed Y (1/α) N := by
    ext ω
    exact ⟨fun ⟨i,k⟩ => Set.mem_iUnion.mpr ⟨i,i,le_rfl,k⟩,fun h => by
      obtain ⟨N,t,_,k⟩ := Set.mem_iUnion.mp h
      exact ⟨t,k⟩⟩
  rw [e,Measure.real,← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ha.le,
    m.measure_iUnion]
  exact iSup_le le

/-- Appendix G validity with arbitrary drift subject to the conditional null. -/
theorem Protocol.validity {J : ℕ → Ω → Branch n} {X : ℕ → Ω → ℝ}
    {u : ℕ → Branch n → Ω → ℝ} (h : Protocol μ ℱ P J X u)
    {α : ℝ} (ha : 0 < α) :
    μ.real {ω | ∃ t, 1/α ≤ wealth (factor P J X) t ω} ≤ α :=
  anytime h.supermartingale (by simp [wealth]) (fun t ω => (h.positive t ω).le) ha

end
end Birrell.Stat
