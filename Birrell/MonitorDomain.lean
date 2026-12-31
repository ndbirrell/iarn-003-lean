module

public import Birrell.MonitorGame
public import Birrell.MonitorReduction

/-! Single components and their finite convex hulls. A record is (m,v,T). -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}

abbrev Record := ℝ × ℝ × ℝ
abbrev Probe (d D : ℕ) := M d d × (Fin D → M d d) × (Fin D → M d d)

def probes (d D : ℕ) : Set (Probe d D) := {x | Detector x.1 x.2.1 x.2.2}
def projections (d k : ℕ) : Set (M d d) := {P | IsStarProjection P ∧ P.rank = k}

def singleRank (G : Game d) (k : ℕ) : Set (ℝ × ℝ) :=
  (fun x => (projectorCost x.2 x.1.1,x.1.2)) '' (G.plays ×ˢ projections d k)

def singleTrial (G : Game d) (π : Fin D → ℝ) : Set Record :=
  (fun x => (projectorCost x.2.1 x.1.1,auxError π x.2.2.1 x.2.2.2,x.1.2)) ''
    (G.plays ×ˢ probes d D)

def rankPairs (G : Game d) (k : ℕ) := convexHull ℝ (singleRank G k)
def observed (G : Game d) (π : Fin D → ℝ) := convexHull ℝ (singleTrial G π)

theorem compact_projections (d k : ℕ) : IsCompact (projections d k) := by
  have eq : projections d k = {P : M d d | P*P = P ∧ Pᴴ = P ∧ P.trace.re = k} := by
    ext P
    constructor
    · rintro ⟨hp,hr⟩
      exact ⟨hp.isIdempotentElem,hp.isSelfAdjoint,by rw [projection_rank_trace hp,hr]⟩
    · rintro ⟨hs,hh,ht⟩
      have hp : IsStarProjection P := ⟨hs,hh⟩
      rw [projection_rank_trace hp] at ht
      exact ⟨hp,by exact_mod_cast ht⟩
  have hc : IsClosed (projections d k) := by
    rw [eq]
    exact (isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
      ((isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
      (isClosed_eq (Complex.continuous_re.comp continuous_id.matrix_trace) continuous_const))
  apply (isCompact_closedBall (0 : M d d) 1).of_isClosed_subset hc
  intro P hp
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hp.1.norm_le

private theorem closed_pos {X : Type} [TopologicalSpace X] {f : X → M d d} (h : Continuous f) :
    IsClosed {x | (f x).PosSemidef} := by
  simp only [← Matrix.nonneg_iff_posSemidef]
  exact isClosed_le continuous_const h

private theorem probe_bound {x : Probe d D} (hx : x ∈ probes d D) :
    ‖x‖ ≤ 1 + (d : ℝ) := by
  obtain ⟨hs,hf,hr,hσ⟩ := hx
  have gap := (Complex.nonneg_iff.mp hr.trace_nonneg).1
  simp only [trace_sub,trace_one,trace_sum,Complex.sub_re,Complex.re_sum,
    Complex.natCast_re,Fintype.card_fin] at gap
  have sz := (Complex.nonneg_iff.mp hs.trace_nonneg).1
  have fz := fun j => (Complex.nonneg_iff.mp (hf j).trace_nonneg).1
  have tot := Finset.sum_nonneg (s := Finset.univ) fun j _ => fz j
  have hn : (0:ℝ) ≤ 1 + d := by positivity
  simp only [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg hn]
  refine ⟨(positive_trace_bound hs).trans (by linarith),?_,?_⟩
  · intro i
    have he := Finset.single_le_sum (fun j _ => fz j) (Finset.mem_univ i)
    exact (positive_trace_bound (hf i)).trans (by linarith)
  · intro i
    apply (positive_trace_bound (hσ i).1).trans
    rw [(hσ i).2,Complex.one_re]
    simp

theorem compact_probes (d D : ℕ) : IsCompact (probes d D) := by
  have hf : IsClosed {x : Probe d D | ∀ j, (x.2.1 j).PosSemidef} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j =>
      closed_pos (f := fun x : Probe d D => x.2.1 j) (by fun_prop)
  have hσ : IsClosed {x : Probe d D | ∀ j, Density (x.2.2 j)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => (compact_densities d).isClosed.preimage
      (f := fun x : Probe d D => x.2.2 j) (by fun_prop)
  have hr := closed_pos (f := fun x : Probe d D => 1 - x.1 - ∑ j, x.2.1 j) (by fun_prop)
  have hc : IsClosed (probes d D) :=
    (closed_pos (f := fun x : Probe d D => x.1) continuous_fst).inter (hf.inter (hr.inter hσ))
  apply (isCompact_closedBall (0 : Probe d D) (1 + (d : ℝ))).of_isClosed_subset hc
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact probe_bound hx

theorem compact_singleRank (G : Game d) (k : ℕ) : IsCompact (singleRank G k) := by
  apply (G.compact.prod (compact_projections d k)).image
  unfold projectorCost
  fun_prop

theorem compact_singleTrial (G : Game d) (π : Fin D → ℝ) : IsCompact (singleTrial G π) := by
  apply (G.compact.prod (compact_probes d D)).image
  unfold projectorCost auxError
  fun_prop

theorem rank_cost {G : Game d} {k : ℕ} {x : ℝ × ℝ} (hx : x ∈ rankPairs G k) :
    x.1 ∈ Set.Icc (0:ℝ) 1 := by
  have hs : singleRank G k ⊆ {y | y.1 ∈ Set.Icc (0:ℝ) 1} := by
    rintro y ⟨⟨z,P⟩,⟨hz,hp⟩,rfl⟩
    have hρ := G.density _ hz
    have h : IsStarProjection P := hp.1
    have pos {A : M d d} (hh : IsStarProjection A) : 0 ≤ (A*z.1).trace.re := by
      have ps := posSemidef_conjTranspose_mul_self A
      rw [show Aᴴ = A from hh.isSelfAdjoint,show A*A = A from hh.isIdempotentElem] at ps
      exact pairing_nonneg ps hρ.1
    have lo := pos h.one_sub
    rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,hρ.2,Complex.sub_re,Complex.one_re] at lo
    change 1 - (P*z.1).trace.re ∈ Set.Icc (0:ℝ) 1
    exact ⟨lo,sub_le_self _ (pos h)⟩
  exact convexHull_min hs ((convex_Icc (0:ℝ) 1).linear_preimage
    (LinearMap.fst ℝ ℝ ℝ)) hx

theorem rank_zero (G : Game d) {k : ℕ} (lo : 0 < k) (hi : k ≤ d) :
    ∃ p : ℝ, (0,p) ∈ rankPairs G k := by
  let i : Fin d := ⟨0,by omega⟩
  let V : unitary (M d d) := 1
  let ρ := axis V i
  obtain ⟨p,hp⟩ := G.free ρ (axis_density V i)
  refine ⟨p,subset_convexHull ℝ _ ⟨((ρ,p),leading V k),⟨hp,leading_rank V hi⟩,?_⟩⟩
  change (projectorCost (leading V k) ρ,p) = (0,p)
  rw [projectorCost,leading,show ρ = axis V i from rfl,axis_action,trace_smul,
    (axis_density V i).2]
  simp [i,lo]

end
end Birrell.Monitor
