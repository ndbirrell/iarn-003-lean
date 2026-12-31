module

public import Birrell.MonitorMaxima

/-! Paper 2 Theorem 1. Exact elimination of the common monitor. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}

variable {G : Game d} {π : Fin D → ℝ}

variable {M V : ℝ}

/-- The reverse direction uses a separate optimal game mixture within
each rank, with the prescribed upper budget, even at zero weight. -/
theorem envelope_feasible (hd : D < d) (hp : Prior π) :
    envelope G π M V ⊆ monitorScores G π M V := by
  rintro _ ⟨w,x,⟨hw,hx,hm,hv⟩,rfl⟩
  let p := fun t : Fin (D+1) => Phi G (d-D+t.val) (x t)
  have h (t : Fin (D+1)) : ∃ q, (q,p t) ∈ rankPairs G (d-D+t.val) ∧ q ≤ x t :=
    (rank_maximum G (k := d-D+t.val) (by omega) (by omega) (hx t).1).1
  choose q hq hle using h
  let y := fun t => (q t,p t)
  have ho : combine π w y ∈ observed G π :=
    grouped_feasible hd hp ⟨w,hw,y,hq,rfl⟩
  rw [combine_eq] at ho
  exact ⟨_,_,ho,(Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (hle t) (hw.1 t)).trans hm,hv⟩

/-- A monitored score is bounded by a feasible envelope term, using
the actual within-rank mean costs. -/
theorem envelope_dominates (hd : D < d) (hp : Prior π) {p : ℝ}
    (hs : p ∈ monitorScores G π M V) :
    ∃ a ∈ envelope G π M V, p ≤ a := by
  obtain ⟨m,v,hz,hm,hv⟩ := hs
  obtain ⟨y',⟨w,hw,y,hy,rfl⟩,hl,hc,he⟩ := (component_reduction hd hp G).1 hz
  rw [combine_eq] at hl hc he
  let x := fun t => (y t).1
  have hx (t) : x t ∈ Set.Icc (0:ℝ) 1 := rank_cost (hy t)
  have ht : Admissible π M V w x := ⟨hw,hx,hl.trans hm,hc.trans hv⟩
  refine ⟨_,⟨w,x,ht,rfl⟩,?_⟩
  change (∑ t, w t * (y t).2) = p at he
  rw [← he]
  apply Finset.sum_le_sum
  intro t _
  exact mul_le_mul_of_nonneg_left ((rank_maximum G (k := d-D+t.val)
    (by omega) (by omega) (hx t).1).2 ⟨x t,hy t,le_rfl⟩) (hw.1 t)

/-- Theorem 1. The common optimum is attained on both sides. Both
constraints use exactly the same weights. Only lower bounds on the
budgets are required, so this includes the full published square. -/
theorem theorem1 (G : Game d) (hd : D < d) (hp : Prior π) (hM : 0 ≤ M) (hV : 0 ≤ V) :
    IsGreatest (monitorScores G π M V) (optimum G π M V) ∧
    IsGreatest (envelope G π M V) (optimum G π M V) := by
  have h := monitor_maximum G hd hp hM hV
  obtain ⟨a,ha,lo⟩ := envelope_dominates hd hp h.1
  have hi : a ≤ optimum G π M V := h.2 (envelope_feasible hd hp ha)
  exact ⟨h,le_antisymm hi lo ▸ ha,fun _ ht => h.2 (envelope_feasible hd hp ht)⟩

theorem theorem1_formula (G : Game d) (hd : D < d) (hp : Prior π)
    (hM : 0 ≤ M) (hV : 0 ≤ V) :
    optimum G π M V =
      sSup {p : ℝ | ∃ w x : Fin (D+1) → ℝ, w ∈ weights (D+1) ∧
        (∀ t, x t ∈ Set.Icc (0:ℝ) 1) ∧
        (∑ t, w t * x t) ≤ M ∧ (∑ t, w t * missed π t) ≤ V ∧
        p = ∑ t, w t * Phi G (d-D+t.val) (x t)} := by
  have he := (theorem1 G hd hp hM hV).2.csSup_eq
  simpa only [envelope,Admissible,and_assoc] using he.symm

/-- Equal auxiliary sampling gives the smallest optimum at every budget. -/
theorem uniform_minimum (G : Game d) (hd : D < d) (hp : Prior π)
    (hM : 0 ≤ M) (hV : 0 ≤ V) : optimum G (uniform D) M V ≤ optimum G π M V := by
  have hu := uniform_prior (positive_D hp)
  exact (theorem1 G hd hp hM hV).2.2
    (prior_monotone (missed_le_uniform hp) (theorem1 G hd hu hM hV).2.1)

end
end Birrell.Monitor
