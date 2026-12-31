module

public import Birrell.AttBase
public import Birrell.MonitorDomain

/-! Compact pure-state records at fixed dimension, for either exclusion rule. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Att
open Matrix Birrell.Monitor
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ}

private abbrev Controls (d : ℕ) := M d 4 × (Fin 3 → M d d) × (Fin 4 → M d d)

private def controls (d : ℕ) (k : Count) : Set (Controls d) :=
  {z | WeightedFour z.1 ∧ (∀ j, BinaryObservable (z.2.1 j)) ∧ valid k z.2.2}

private theorem controls_compact (k : Count) : IsCompact (controls d k) := by
  have a : IsClosed {z : Controls d | WeightedFour z.1} := by
    simp_rw [diag_weighted]
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_eq (f := fun z : Controls d => (z.1ᴴ*z.1) i i) (by fun_prop) continuous_const
  have b : IsClosed {z : Controls d | ∀ j, BinaryObservable (z.2.1 j)} := by
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro j
    have f : Continuous (fun z : Controls d => z.2.1 j) := by fun_prop
    exact (isClosed_eq f.matrix_conjTranspose f).inter (isClosed_le f.norm continuous_const)
  have c : IsClosed {z : Controls d | ∀ i, (z.2.2 i).PosSemidef} := by
    simp only [← Matrix.nonneg_iff_posSemidef]
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (show Continuous (fun z : Controls d => z.2.2 i) by fun_prop)
  have s : IsClosed {z : Controls d | (∑ i, z.2.2 i) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have f : IsClosed {z : Controls d | k = .three → ∃ i, z.2.2 i = 0} := by
    cases k
    · simp only [true_implies, eq_self]
      rw [Set.ofPred_exists]
      exact isClosed_iUnion_of_finite fun i =>
        isClosed_eq (f := fun z : Controls d => z.2.2 i) (by fun_prop) continuous_const
    · simp
  have cl : IsClosed (controls d k) := a.inter (b.inter (c.inter (s.inter f)))
  apply (isCompact_closedBall (0 : Controls d) ((d : ℝ) + 1)).of_isClosed_subset cl
  rintro z ⟨ha,hb,hc,hd,_⟩
  have hn : (0:ℝ) ≤ d + 1 := by positivity
  rw [Metric.mem_closedBall, dist_zero_right]
  simp only [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg hn]
  refine ⟨?_,fun j => (hb j).2.trans (by simp),fun i => ?_⟩
  · have h := positive_trace_bound (posSemidef_conjTranspose_mul_self z.1)
    have ht : (z.1ᴴ*z.1).trace = 1 := by
      simp only [Matrix.trace,diag_apply,diag_weighted.mp ha]
      norm_num
    rw [ht,Complex.one_re,l2_opNorm_conjTranspose_mul_self] at h
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  · exact (povm_bound hc hd i).trans (by simp)

private abbrev Domain (d : ℕ) := Controls d × M d d

private def readout (z : Domain d) : ℝ × ℝ × ℝ :=
  (paperCost z.2 (letters z.1.1), success z.1.2.1 (letters z.1.1),
    matchLoss (letters z.1.1) z.1.2.2)

private theorem letters_cont (i : Fin 4) :
    Continuous (fun z : Domain d => letters z.1.1 i) := by
  unfold letters
  refine Continuous.const_smul (g := fun z : Domain d => pureLetters z.1.1 i) ?_ (4:ℂ)
  apply continuous_matrix
  intro a b
  simp only [pureLetters,of_apply]
  fun_prop

private theorem readout_cont : Continuous (readout (d := d)) := by
  have hc (i : Fin 4) := letters_cont (d := d) i
  unfold readout
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · unfold paperCost
    fun_prop
  · unfold success
    refine continuous_const.add (Continuous.div_const (continuous_finsetSum _ fun j _ => ?_) _)
    have hw : Continuous (fun z : Domain d => walsh (withPrior (letters z.1.1)) j) := by
      fin_cases j <;> simp [walsh,withPrior] <;> fun_prop
    exact Complex.continuous_re.comp ((show Continuous (fun z : Domain d => z.1.2.1 j)
      by fun_prop).mul hw).matrix_trace
  · unfold matchLoss
    fun_prop

/-- A rank-two plane stays in the compact domain even for rank-deficient ensembles. -/
theorem compact_records (d : ℕ) (ν : Budget) (k : Count) (e : ℝ) :
    IsCompact (records d ν k e) := by
  let B := {z : Domain d | ν = .cap → ∀ i, 1-(z.2 * letters z.1.1 i).trace.re ≤ e}
  have cl : IsClosed B := by
    unfold B
    cases ν
    · simp
    · simp only [true_implies, eq_self]
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      have hc := letters_cont (d := d) i
      exact isClosed_le (continuous_const.sub
        (Complex.continuous_re.comp (continuous_snd.mul hc).matrix_trace)) continuous_const
  have eq : records d ν k e =
      readout '' ((controls d k ×ˢ projections d 2) ∩ B) := by
    ext ⟨c,p,l⟩
    constructor
    · rintro ⟨A,P,O,D,ha,hp,hr,ho,hd,hc,rfl,rfl,rfl⟩
      exact ⟨((A,O,D),P),⟨⟨⟨ha,ho,hd⟩,hp,hr⟩,hc⟩,rfl⟩
    · rintro ⟨⟨⟨A,O,D⟩,P⟩,⟨⟨⟨ha,ho,hd⟩,hp,hr⟩,hc⟩,eq⟩
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
      exact ⟨A,P,O,D,ha,hp,hr,ho,hd,hc,rfl,rfl,rfl⟩
  rw [eq]
  exact (((controls_compact k).prod (compact_projections d 2)).inter_right cl).image readout_cont

end
end Birrell.Decode.Att
