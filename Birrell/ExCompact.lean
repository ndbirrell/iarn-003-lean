module

public import Birrell.DecodeTheorem

/-! The compact four-dimensional domain for the exclusion problem. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

abbrev Data := M 4 4 × (Fin 3 → M 4 4) × (Fin 4 → M 4 4)

def feasible : Set Data :=
  {z | WeightedFour z.1 ∧ (∀ j, BinaryObservable (z.2.1 j)) ∧ NullExclusion z.2.2}

private theorem feasible_closed : IsClosed feasible := by
  have a : IsClosed {z : Data | WeightedFour z.1} := by
    simp_rw [diag_weighted]
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_eq (f := fun z : Data => (z.1ᴴ*z.1) i i) (by fun_prop) continuous_const
  have b : IsClosed {z : Data | ∀ j, BinaryObservable (z.2.1 j)} := by
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro j
    have f : Continuous (fun z : Data => z.2.1 j) := by fun_prop
    exact (isClosed_eq f.matrix_conjTranspose f).inter (isClosed_le f.norm continuous_const)
  have c : IsClosed {z : Data | ∀ i, (z.2.2 i).PosSemidef} := by
    simp only [← Matrix.nonneg_iff_posSemidef]
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (show Continuous (fun z : Data => z.2.2 i) by fun_prop)
  have d : IsClosed {z : Data | (∑ i, z.2.2 i) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have f : IsClosed {z : Data | ∃ i, z.2.2 i = 0} := by
    rw [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_eq (f := fun z : Data => z.2.2 i) (by fun_prop) continuous_const
  exact a.inter (b.inter (c.inter (d.inter f)))

theorem feasible_compact : IsCompact feasible := by
  apply (isCompact_closedBall (0 : Data) 4).of_isClosed_subset feasible_closed
  rintro z ⟨ha,hb,hc,hd,_⟩
  have hn : (0:ℝ) ≤ 4 := by norm_num
  rw [Metric.mem_closedBall, dist_zero_right]
  simp only [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg hn]
  refine ⟨?_,fun j => (hb j).2.trans (by norm_num),?_⟩
  · have h := positive_trace_bound (posSemidef_conjTranspose_mul_self z.1)
    have ht : (z.1ᴴ*z.1).trace = 1 := by
      simp only [Matrix.trace,diag_apply,diag_weighted.mp ha]
      norm_num
    rw [ht,Complex.one_re] at h
    have he : ‖z.1ᴴ*z.1‖ = ‖z.1‖ * ‖z.1‖ := CStarRing.norm_star_mul_self
    nlinarith
  · intro i
    have hf (j) := (Complex.nonneg_iff.mp (hc j).trace_nonneg).1
    have he := Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
    apply (positive_trace_bound (hc i)).trans
    apply he.trans
    rw [← Complex.re_sum,← trace_sum,hd,trace_one]
    norm_num

theorem feasible_cont :
    Continuous (fun z : Data => matchLoss (letters4 z.1) z.2.2) ∧
    Continuous (fun z : Data => projectorCost J (z.1*z.1ᴴ)) ∧
    ∀ j, Continuous (fun z : Data => response (pureLetters z.1) z.2.1 j) := by
  have hc (i : Fin 4) : Continuous (fun z : Data => pureLetters z.1 i) := by
    apply continuous_matrix
    intro a b
    simp only [pureLetters,of_apply]
    fun_prop
  refine ⟨?_,?_,?_⟩
  · change Continuous (fun z : Data => ∑ i, (z.2.2 i * ((4 : ℂ) • pureLetters z.1 i)).trace.re)
    apply continuous_finsetSum
    intro i _
    exact Complex.continuous_re.comp ((show Continuous (fun z : Data => z.2.2 i) by fun_prop).mul
      ((hc i).const_smul (4:ℂ))).matrix_trace
  · unfold projectorCost
    fun_prop
  · intro j
    have hw : Continuous (fun z : Data => walsh (pureLetters z.1) j) := by
      fin_cases j <;> simp [walsh] <;> fun_prop
    exact Complex.continuous_re.comp ((show Continuous (fun z : Data => z.2.1 j) by fun_prop).mul hw).matrix_trace

end
end Birrell.Decode
