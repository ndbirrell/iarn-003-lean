module

public import Birrell.MonitorHull
public import Birrell.MonitorObjectives

/-! Existence of the three maxima and reduction of arbitrary shared-seed means to finite mixtures. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}

variable {G : Game d} {π : Fin D → ℝ}

open MeasureTheory Filter

theorem shared_rank {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {f : Ω → ℝ × ℝ}
    (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, f x ∈ singleRank G k) :
    (∫ x, f x ∂μ) ∈ rankPairs G k :=
  shared_average (compact_singleRank G k) hf h

theorem shared_trial {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → Record}
    (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, f x ∈ singleTrial G π) :
    (∫ x, f x ∂μ) ∈ observed G π :=
  shared_average (compact_singleTrial G π) hf h

theorem four_components {z : Record} (hz : z ∈ observed G π) :
    ∃ n ≤ 4, ∃ (w : Fin n → ℝ) (x : Fin n → Record),
      w ∈ weights n ∧ (∀ i, x i ∈ singleTrial G π) ∧ ∑ i, w i • x i = z := by
  rw [observed, finite_hull] at hz
  simp only [Set.mem_iUnion,exists_prop,Finset.mem_range] at hz
  obtain ⟨n,hn,⟨w,x⟩,⟨hw,hx⟩,he⟩ := hz
  have dim : Module.finrank ℝ Record = 3 := by simp [Record,Module.finrank_prod]
  exact ⟨n,by omega,w,x,hw,hx,he⟩

theorem rank_maximum (G : Game d) {k : ℕ} (lo : 0 < k) (hi : k ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    IsGreatest (rankScores G k x) (Phi G k x) := by
  let K := rankPairs G k ∩ {z : ℝ × ℝ | z.1 ≤ x}
  have hc : IsCompact K := (compact_hull (compact_singleRank G k)).inter_right
    (isClosed_le continuous_fst continuous_const)
  obtain ⟨p,hp⟩ := rank_zero G lo hi
  obtain ⟨z,hz,hmax⟩ := hc.exists_isMaxOn ⟨(0,p),hp,hx⟩ continuous_snd.continuousOn
  have m : IsGreatest (rankScores G k x) z.2 := by
    refine ⟨⟨z.1,hz.1,hz.2⟩,?_⟩
    rintro s ⟨q,hq,he⟩
    exact hmax (a := (q,s)) ⟨hq,he⟩
  rwa [Phi,m.csSup_eq]

theorem monitor_maximum (G : Game d) (hd : D < d) (hp : Prior π)
    {M V : ℝ} (hM : 0 ≤ M) (hV : 0 ≤ V) :
    IsGreatest (monitorScores G π M V) (optimum G π M V) := by
  let K := observed G π ∩ {z : Record | z.1 ≤ M ∧ z.2.1 ≤ V}
  have hc : IsCompact K := (compact_hull (compact_singleTrial G π)).inter_right
    ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le (continuous_fst.comp continuous_snd) continuous_const))
  obtain ⟨p,m,v,hz,hm,hv⟩ := monitor_nonempty G hd hp hM hV
  obtain ⟨z,hz,hmax⟩ := hc.exists_isMaxOn ⟨(m,v,p),hz,hm,hv⟩
    (continuous_snd.comp continuous_snd).continuousOn
  have h : IsGreatest (monitorScores G π M V) z.2.2 := by
    refine ⟨⟨z.1,z.2.1,hz.1,hz.2⟩,?_⟩
    rintro s ⟨m,v,hs,hm,hv⟩
    exact hmax (a := (m,v,s)) ⟨hs,hm,hv⟩
  rwa [optimum,h.csSup_eq]

/-- A nonnegative price is attained at the actual mean cost of a
maximising pair. A budget with slack cannot improve that price. -/
theorem price_maximum (G : Game d) {k : ℕ} (lo : 0 < k) (hi : k ≤ d)
    {b : ℝ} (hb : 0 ≤ b) : IsGreatest (prices G k b) (price G k b) := by
  let f := fun z : ℝ × ℝ => z.2 - b*z.1
  obtain ⟨p,hp⟩ := rank_zero G lo hi
  have hc : IsCompact (rankPairs G k) := compact_hull (compact_singleRank G k)
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn ⟨(0,p),hp⟩
    (show Continuous f by unfold f; fun_prop).continuousOn
  have bound (x : ℝ) (hx : 0 ≤ x) : Phi G k x - b*x ≤ f z := by
    obtain ⟨q,hq,hqx⟩ := (rank_maximum G lo hi hx).1
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hqx hb) _).trans (hm hq)
  have c := rank_cost hz
  have h : IsGreatest (prices G k b) (f z) := by
    refine ⟨⟨z.1,c,le_antisymm (bound z.1 c.1) ?_⟩,?_⟩
    · exact sub_le_sub ((rank_maximum G lo hi c.1).2 ⟨z.1,hz,le_rfl⟩) le_rfl
    · rintro _ ⟨x,hx,rfl⟩
      exact bound x hx.1
  rwa [price,h.csSup_eq]

end
end Birrell.Monitor
