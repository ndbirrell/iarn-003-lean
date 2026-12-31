module

public import Birrell.LatData
public import Birrell.LatTotal

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}
local notation "Mat" => M d d
variable {ρ σ : Fin 4 → M d d} {P : M d d} {t : Fin 4 → ℝ} {q : ℝ}

variable {O : M d d}

theorem reading {A : Mat} (b : A.PosSemidef) (o : BinaryObservable O) :
    (O*A).trace.re ≤ A.trace.re := by
  have l := trace_le_traceNorm b.isHermitian o.bounded
  rwa [traceNorm,CFC.abs_of_nonneg _ b.nonneg] at l

private theorem area (o : BinaryObservable O) (p : IsStarProjection P) (pr : P.rank=2) :
    sqF (P*O) ≤ 2 := by
  have c : BinaryObservable (O*O) := by
    refine ⟨?_,(norm_mul_le _ _).trans ?_⟩
    · exact show (O*O)ᴴ=O*O by rw [conjTranspose_mul,o.1.eq]
    · simpa using mul_le_mul o.2 o.2 (norm_nonneg _) zero_le_one
  have l := reading (star_pos p) c
  rw [projection_rank_trace p,pr] at l
  rw [sqF,hs,conjTranspose_mul,show Pᴴ=P from p.isSelfAdjoint,o.1.eq,← Matrix.mul_assoc,
    Matrix.mul_assoc O P,show P*P=P from p.isIdempotentElem,trace_mul_cycle]
  simpa using l

private theorem block_sq {A C : Mat} (h : (Aᴴ*C).trace = 0) :
    sqF (A+(C+C)) = sqF A + 4*sqF C := by
  have k : (Cᴴ*A).trace = 0 := by
    rw [← conjTranspose_conjTranspose A,← conjTranspose_mul,trace_conjTranspose,h,star_zero]
  simp only [sqF,hs,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,trace_add,Complex.add_re,h,k]
  simp;ring

private theorem block_response {Q B : Mat} (p : IsStarProjection P) (pr : P.rank=2)
    (b : B.IsHermitian) (o : BinaryObservable O) (u : Q=1-P) :
    (O*B).trace.re ≤ (O*(Q*B*Q)).trace.re + Real.sqrt (2*sqF (P*B*P)+8*sqF (P*B*Q)) := by
  let A := P*B*P
  let C := P*B*Q
  have pp : P*P=P := p.isIdempotentElem
  have ph : Pᴴ=P := p.isSelfAdjoint
  have qh : Qᴴ=Q := by rw [u,conjTranspose_sub,conjTranspose_one,ph]
  have id : B = Q*B*Q + A + C + Cᴴ := by
    unfold A C
    rw [conjTranspose_mul,conjTranspose_mul,b.eq,ph,qh,u]
    noncomm_ring
  have cross : (Aᴴ*C).trace = 0 := by
    unfold A C
    rw [conjTranspose_mul,ph,← Matrix.mul_assoc,trace_mul_cycle,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,show Q*P=0 by rw [u,Matrix.sub_mul,Matrix.one_mul,pp,sub_self],
      Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul,trace_zero]
  have a : P*A=A := by unfold A;rw [← Matrix.mul_assoc,← Matrix.mul_assoc,pp]
  have c : P*C=C := by unfold C;rw [← Matrix.mul_assoc,← Matrix.mul_assoc,pp]
  have e : (O*Cᴴ).trace.re = (O*C).trace.re := by
    rw [trace_mul_comm,← Complex.conj_re (O*C).trace,← Complex.star_def,
      ← trace_conjTranspose,conjTranspose_mul O C,o.1.eq]
  have w : (O*B).trace.re = (O*(Q*B*Q)).trace.re + hs (P*O) (A+(C+C)) := by
    conv_lhs => rw [id]
    rw [hs,conjTranspose_mul P O,ph,o.1.eq,Matrix.mul_assoc O P,Matrix.mul_add P,Matrix.mul_add P,a,c]
    simp only [Matrix.mul_add,trace_add,Complex.add_re,e]
    ring
  rw [w]
  apply add_le_add le_rfl
  apply Real.le_sqrt_of_sq_le
  apply (frob_cs _ _).trans
  apply (mul_le_mul_of_nonneg_right (area o p pr) (frob_nn _)).trans
  rw [block_sq cross]
  unfold A C
  linarith

def measureU (P : Mat) (ρ : Fin 4 → Mat) (j : Fin 3) :=
  2*sqF (P*part ρ j*P) + 8*sqF (P*part ρ j*(1-P))

theorem read_bound (h : Projected ρ P σ t q) (o : BinaryObservable O) (j : Fin 3) :
    (O*part ρ j).trace.re ≤ q + Real.sqrt (measureU P ρ j) := by
  let Q := 1-P
  have hd (i) : (ρ i)ᴴ = ρ i := (h.dens i).1.isHermitian.eq
  have b : (part ρ j).IsHermitian := by
    change (part ρ j)ᴴ=_
    fin_cases j <;> simp [part,walsh,conjTranspose_add,conjTranspose_sub,hd]
  apply (block_response h.plane h.rank b o (show Q=1-P from rfl)).trans
  apply add_le_add _ le_rfl
  have r (i) : |(O*(Q*ρ i*Q)).trace.re| ≤ t i := by
    have a := (h.dens i).1.mul_mul_conjTranspose_same Q
    rw [show Qᴴ=Q from h.plane.one_sub.isSelfAdjoint] at a
    have e : (Q*ρ i*Q).trace.re = t i := by
      rw [trace_mul_cycle,show Q*Q=Q from h.plane.one_sub.isIdempotentElem];exact h.exterior i
    have n : BinaryObservable (-O) := ⟨o.1.neg,by rw [norm_neg];exact o.2⟩
    have u := reading a n
    rw [Matrix.neg_mul,trace_neg,Complex.neg_re] at u
    exact abs_le.mpr ⟨by linarith,(reading a o).trans e.le⟩
  have y := h.cost
  rw [Fin.sum_univ_four] at y
  have k (i : Fin 4) := abs_le.mp (r i)
  fin_cases j <;>
    norm_num [part,walsh,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_sub,
      Matrix.add_mul,Matrix.sub_mul,trace_add,trace_sub,trace_smul,Complex.mul_re] <;>
    linarith only [k 0,k 1,k 2,k 3,y]

end
end Birrell.Lat
