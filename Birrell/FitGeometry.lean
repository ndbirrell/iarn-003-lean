module

public import Birrell.FourFit
public import Birrell.BestProjector

/-! Comparison in the original space and in the padded four-space.
The coordinate map sends each weighted state back to the original one. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section

/-- The retained three-dimensional summand of the padded space. -/
def retainedProjection : Op :=
  Matrix.diagonal (fun a => if a = Sum.inr 0 then 0 else 1)

theorem retained_spec : IsStarProjection retainedProjection ∧ retainedProjection.rank = 3 := by
  classical
  refine ⟨⟨?_,?_⟩,?_⟩
  · show retainedProjection * retainedProjection = retainedProjection
    rw [retainedProjection, diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => by split <;> simp)
  · show retainedProjectionᴴ = retainedProjection
    simp [retainedProjection]
  · rw [retainedProjection, rank_diagonal, Fintype.card_subtype]
    have e : (Finset.univ.filter fun i : Ix =>
        (if i = Sum.inr 0 then (0:ℂ) else 1) ≠ 0) = Finset.univ.erase (.inr 0) := by
      ext i
      by_cases h : i = .inr 0 <;> simp [h]
    rw [e, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Ix]

namespace FourFit
variable {ι : Type} [Fintype ι] {A : Matrix ι (Fin 4) ℂ} (f : FourFit A)

theorem ket_eq (i : Fin 4) :
    ket f.U f.b i = f.C.submatrix id (fun _ : Fin 1 => i) := by
  ext (a|a) k : 2 <;> rfl

theorem iso_ket (i : Fin 4) : f.Tᴴ * f.T * ket f.U f.b i = ket f.U f.b i := by
  rw [f.ket_eq]
  exact congrArg (fun B : Matrix Ix (Fin 4) ℂ => B.submatrix id (fun _ : Fin 1 => i)) f.iso

theorem recover_ket (i : Fin 4) :
    f.T * ket f.U f.b i = A.submatrix id (fun _ : Fin 1 => i) := by
  rw [f.ket_eq]
  exact congrArg (fun B : Matrix ι (Fin 4) ℂ => B.submatrix id (fun _ : Fin 1 => i)) f.recover

theorem image_eq : imagePrep f.T f.U f.b = pureLetters A := by
  funext i
  rw [imagePrep, prep, ← Matrix.mul_assoc, Matrix.mul_assoc, ← conjTranspose_mul,
    f.recover_ket]
  ext a c : 2
  simp [pureLetters, Matrix.mul_apply]

theorem padded_cost (ha : WeightedFour A) :
    projectorCost retainedProjection (f.C * f.Cᴴ) = cost f.b := by
  have h := f.sum_one ha
  rw [Fintype.sum_sum_type, Fin.sum_univ_one] at h
  rw [projectorCost, f.mean, f.cost_eq, retainedProjection, diagonalMean,
    diagonal_mul_diagonal, trace_diagonal, Fintype.sum_sum_type, Fin.sum_univ_one]
  simp [Complex.re_sum]
  linarith

theorem padded_minimum (ha : WeightedFour A) {P : Op}
    (hp : IsStarProjection P) (hr : P.rank ≤ 3) :
    projectorCost retainedProjection (f.C * f.Cᴴ) ≤ projectorCost P (f.C * f.Cᴴ) := by
  rw [f.padded_cost ha, f.cost_eq, f.mean]
  have ht : ‖(1 : Op)‖ ≤ 1 := by simp
  simpa using projector_cost_bound ht (f.nonneg _) f.least (f.sum_one ha) hp hr

/-- The best cost vanishes exactly on tuples spanning at most three dimensions. -/
theorem zero_cost_iff : cost f.b = 0 ↔ A.rank ≤ 3 := by
  classical
  have rank : A.rank = (Finset.univ.filter fun i => f.d i ≠ 0).card := by
    rw [← rank_conjTranspose_mul_self A, ← f.gram, rank_conjTranspose_mul_self,
      ← rank_self_mul_conjTranspose f.C, f.mean, diagonalMean, rank_diagonal,
      Fintype.card_subtype]
    simp
  rw [rank, f.cost_eq]
  have c : (Finset.univ : Finset Ix).card = 4 := by simp [Ix]
  constructor
  · intro h
    have miss : (Sum.inr 0 : Ix) ∉ Finset.univ.filter (fun i => f.d i ≠ 0) := by simp [h]
    have lt := Finset.card_lt_univ_of_notMem miss
    rw [show Fintype.card Ix = 4 by simp [Ix]] at lt
    exact Nat.le_of_lt_succ lt
  · intro h
    by_contra e
    have all : (Finset.univ.filter fun i => f.d i ≠ 0) = Finset.univ := by
      exact Finset.filter_true_of_mem fun i _ =>
        ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (f.nonneg _) (Ne.symm e)) (f.least i))
    rw [all,c] at h
    omega

variable [DecidableEq ι]

/-- Compare to the specified projector in the original space. -/
theorem cost_le (ha : WeightedFour A) {P : Matrix ι ι ℂ}
    (hp : IsStarProjection P) (hr : P.rank ≤ 3) :
    cost f.b ≤ projectorCost P (A * Aᴴ) := by
  rw [f.cost_eq, f.transport_mean]
  exact projector_cost_bound f.bound (f.nonneg _) f.least (f.sum_one ha) hp hr

/-- In ambient dimension at least three the bound is attained there too. -/
theorem ambient_minimum (ha : WeightedFour A) (hc : 3 ≤ Fintype.card ι) :
    ∃ P : Matrix ι ι ℂ, IsStarProjection P ∧ P.rank = 3 ∧
      projectorCost P (A * Aᴴ) = cost f.b ∧
      ∀ Q : Matrix ι ι ℂ, IsStarProjection Q → Q.rank ≤ 3 →
        projectorCost P (A * Aᴴ) ≤ projectorCost Q (A * Aᴴ) := by
  obtain ⟨P,hp,hr,_,eq⟩ := minimum_three f.bound (f.nonneg _) f.least
    (f.sum_one ha) f.iso_mean hc
  have e : projectorCost P (A * Aᴴ) = cost f.b := by rw [f.transport_mean, eq, f.cost_eq]
  exact ⟨P,hp,hr,e,fun _ hq hk => e.le.trans (f.cost_le ha hq hk)⟩

end FourFit
end
end Birrell
