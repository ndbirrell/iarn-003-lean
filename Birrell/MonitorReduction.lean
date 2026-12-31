module

public import Birrell.MonitorEncoding
public import Birrell.MonitorFan
public import Birrell.MonitorLayers
public import Birrell.MonitorPrior

/-! Section II. Optimal auxiliary readout and both directions of the reduction on one component. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}

variable {π : Fin D → ℝ} {S : M d d} {F σ : Fin D → M d d}

theorem aux_bound (hd : D < d) (hp : Prior π) (h : Detector S F σ)
    {V : unitary (M d d)} {s : Fin d → ℝ} (he : S = spectralMat V s)
    (ho : Antitone s) (hb : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) :
    (∑ j, π j * s (slot hd j)) ≤ auxError π F σ := by
  have b := weight_tails (f := fun j => (F j * σ j).trace.re)
    (g := fun j => 1 - s (slot hd j)) hp (fan_tail hd h he ho hb)
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hp.2.2] at b
  unfold auxError
  linarith

/-- The weighted auxiliary optimum for a fixed pass effect, with the
ordered indexing of the paper. The auxiliary states may be mixed. -/
theorem fixed_pass_maximum (hd : D < d) (hp : Prior π) (V : unitary (M d d))
    {s : Fin d → ℝ} (ho : Antitone s) (hb : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest {p : ℝ | ∃ F σ : Fin D → M d d, Detector (spectralMat V s) F σ ∧
        p = ∑ j, π j * (F j * σ j).trace.re}
      (∑ j, π j * (1 - s (slot hd j))) := by
  constructor
  · obtain ⟨G,τ,h,hz⟩ := aux_encoding hd V hb
    exact ⟨G,τ,h,by simp only [hz]⟩
  · rintro _ ⟨G,τ,h,rfl⟩
    exact weight_tails (f := fun j => (G j * τ j).trace.re)
      (g := fun j => 1 - s (slot hd j)) hp (fan_tail hd h rfl ho hb)

/-- Pass a rank-(r+t) projector. The first t labels have zero success,
and each remaining label is identified with certainty. -/
theorem pass_projector (hd : D < d) (hp : Prior π) {P : M d d}
    (hP : IsStarProjection P) {t : Fin (D+1)} (hr : P.rank = d-D+t.val) :
    ∃ F σ : Fin D → M d d, Detector P F σ ∧ auxError π F σ = missed π t ∧
      ∀ j, (F j * σ j).trace.re = if j.val < t.val then 0 else 1 := by
  obtain ⟨V,he⟩ := sorted_projector hP
  rw [hr] at he
  let s := fun i : Fin d => if i.val < d-D+t.val then (1:ℝ) else 0
  have hb : ∀ i, s i ∈ Set.Icc (0:ℝ) 1 := by intro i; unfold s; split <;> simp
  obtain ⟨G,τ,h,hz⟩ := aux_encoding hd V hb
  refine ⟨G,τ,he.symm ▸ h,aux_error_eq hp hd hz |>.trans ?_,?_⟩
  · apply Finset.sum_congr rfl
    intro j _
    by_cases lt : j.val < t.val <;> simp [s,slot,lt]
  · intro j
    rw [hz]
    by_cases lt : j.val < t.val <;> simp [s,slot,lt]

/-- A finite lottery of exactly ranked pass projectors weakly improves
both costs and leaves the game component untouched. -/
theorem reduce_detector (hd : D < d) (hp : Prior π) (h : Detector S F σ)
    {ρ : M d d} (hρ : Density ρ) :
    ∃ (w : Fin (D+1) → ℝ) (P : Fin (D+1) → M d d),
      (∀ t, 0 ≤ w t) ∧ (∑ t, w t) = 1 ∧
      (∀ t, IsStarProjection (P t) ∧ (P t).rank = d-D+t.val) ∧
      (∑ t, w t * projectorCost (P t) ρ) ≤ projectorCost S ρ ∧
      (∑ t, w t * missed π t) ≤ auxError π F σ := by
  obtain ⟨V,s,he,ho,hb⟩ := sorted_effect h.1 (detector_complement h)
  obtain ⟨w,hw,ht,hm,hle⟩ := layers hd V ho hb
  let P := fun t : Fin (D+1) => leading V (d-D+t.val)
  refine ⟨w,P,hw,ht,fun t => leading_rank _ (by omega),?_,?_⟩
  · have htr := pairing_nonneg hle hρ.1
    simp only [Matrix.sub_mul,trace_sub,Complex.sub_re,Matrix.sum_mul,trace_sum,
      Complex.re_sum,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at htr
    simp only [projectorCost,P,he,mul_sub,mul_one,Finset.sum_sub_distrib,ht]
    linarith
  · apply le_trans _ (aux_bound hd hp h he ho hb)
    unfold missed
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply le_of_eq
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hm j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split <;> simp [mul_comm]

end
end Birrell.Monitor
