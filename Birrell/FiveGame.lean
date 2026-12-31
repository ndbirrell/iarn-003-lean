module

public import Birrell.MonitorGame

/-! The four-state game with a presampled omitted label and one common monitor. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Five
open Matrix Birrell.Monitor
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ}

abbrev Receiver (d : ℕ) := (Fin 3 → M d d) × (Fin 3 → M d d) × (Fin 4 → M d d)

def receivers (d : ℕ) : Set (Receiver d) :=
  {w | (∀ j, BinaryEffects (w.1 j) (w.2.1 j)) ∧ NullExclusion w.2.2}

/-- Binary POVMs and a four-label exclusion POVM with at least one zero
effect. The omitted label may differ between components. -/
theorem receivers_compact (d : ℕ) : IsCompact (receivers d) := by
  have ps {f : Receiver d → M d d} (hf : Continuous f) :
      IsClosed {w | (f w).PosSemidef} := by
    simp only [← Matrix.nonneg_iff_posSemidef]
    exact isClosed_le continuous_const hf
  have he : IsClosed {w : Receiver d | ∀ j, BinaryEffects (w.1 j) (w.2.1 j)} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun j => ?_
    have a : Continuous (fun w : Receiver d => w.1 j) := by fun_prop
    have b : Continuous (fun w : Receiver d => w.2.1 j) := by fun_prop
    exact (ps a).inter ((ps b).inter (isClosed_eq (a.add b) continuous_const))
  have h (i) : Continuous (fun w : Receiver d => w.2.2 i) := by fun_prop
  have hp : IsClosed {w : Receiver d | ∀ i, (w.2.2 i).PosSemidef} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => ps (h i)
  have hz : IsClosed {w : Receiver d | ∃ i, w.2.2 i = 0} := by
    rw [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq (h i) continuous_const
  have hc : IsClosed (receivers d) :=
    he.inter (hp.inter ((isClosed_eq (continuous_finsetSum _ fun i _ => h i)
      continuous_const).inter hz))
  apply (isCompact_closedBall (0 : Receiver d) (Fintype.card (Fin d) : ℝ)).of_isClosed_subset hc
  rintro w ⟨hb,hl⟩
  have ub (j : Fin 3) : ‖w.1 j‖ ≤ (Fintype.card (Fin d) : ℝ) ∧
      ‖w.2.1 j‖ ≤ (Fintype.card (Fin d) : ℝ) := by
    let A : Fin 2 → M d d := ![w.1 j,w.2.1 j]
    have ha : ∀ i, (A i).PosSemidef := by
      intro i
      fin_cases i
      · exact (hb j).1
      · exact (hb j).2.1
    have hs : ∑ i, A i = 1 := by rw [Fin.sum_univ_two]; exact (hb j).2.2
    exact ⟨povm_bound ha hs 0,povm_bound ha hs 1⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  simp only [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  exact ⟨fun j => (ub j).1,fun j => (ub j).2,povm_bound hl.1 hl.2.1⟩

theorem receivers_nonempty (d : ℕ) : (receivers d).Nonempty := by
  refine ⟨(fun _ => 1, fun _ => 0, ![1,0,0,0]),
    fun _ => ⟨PosSemidef.one,PosSemidef.zero,add_zero _⟩,?_,?_,⟨1,rfl⟩⟩
  · intro i
    fin_cases i
    · exact PosSemidef.one
    all_goals exact PosSemidef.zero
  · simp [Fin.sum_univ_four]

def score (γ : ℝ) (x : (Fin 4 → M d d) × Receiver d) :=
  paperSuccess x.1 x.2.1 x.2.2.1 - γ * matchLoss x.1 x.2.2.2

theorem continuous_score (d : ℕ) (γ : ℝ) : Continuous (score (d := d) γ) := by
  have hc (j : Fin 3) (i : Fin 4) :
      Continuous (fun x : (Fin 4 → M d d) × Receiver d =>
        correctEffect x.2.1 x.2.2.1 j i) := by
    fin_cases j <;> fin_cases i <;> simp [correctEffect] <;> fun_prop
  unfold score paperSuccess matchLoss
  fun_prop (disch := exact hc _ _)

/-- The compact game in Theorem 1, with the preparations and measurements
of Theorem 5. The penalty multiplies the sum of the four match probabilities. -/
def game (d : ℕ) (γ : ℝ) : Monitor.Game d :=
  continuousGame (p := fun _ : Fin 4 => 1/4) (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_four]) (receivers_compact d) (receivers_nonempty d)
    (score γ) (continuous_score d γ)

theorem plays_iff {γ : ℝ} {z : M d d × ℝ} :
    z ∈ (game d γ).plays ↔
    ∃ (ρ : Fin 4 → M d d) (E F : Fin 3 → M d d) (L : Fin 4 → M d d),
      (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧ NullExclusion L ∧
      z = ((1/4:ℂ) • ∑ i, ρ i, paperSuccess ρ E F - γ * matchLoss ρ L) := by
  have hm (ρ : Fin 4 → M d d) :
      gameMean (fun _ => 1/4) ρ = (1/4:ℂ) • ∑ i, ρ i := by
    simp [gameMean,Finset.smul_sum]
  constructor
  · rintro ⟨⟨ρ,E,F,L⟩,⟨hr,he,hl⟩,rfl⟩
    exact ⟨ρ,E,F,L,hr,he,hl,Prod.ext (hm ρ) rfl⟩
  · rintro ⟨ρ,E,F,L,hr,he,hl,rfl⟩
    exact ⟨(ρ,E,F,L),⟨hr,he,hl⟩,Prod.ext (hm ρ) rfl⟩

end
end Birrell.Five
