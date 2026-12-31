module

public import Birrell.TenDefs
public import Birrell.TenInflate

@[expose] public section
set_option autoImplicit false
namespace Birrell.Ten
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp εg εp : ℝ}

variable {π : Fin D → ℝ} {S R : M n n} {H σ : Fin D → M n n}

/-- Each individual auxiliary effect is a contraction, including
when some alarm or identification outcomes are declared invalid. -/
theorem label_complement (f : Detector S H σ) (j : Fin D) : (1-H j).PosSemidef := by
  have k : H j ≤ ∑ i, H i :=
    Finset.single_le_sum (fun i _ => (f.2.1 i).nonneg) (Finset.mem_univ j)
  have g := f.2.2.1.add f.1
  have q : (1-∑ i, H i).PosSemidef := by
    convert g using 1
    abel
  exact nonneg_iff_posSemidef.mp (sub_nonneg.mpr (k.trans (sub_nonneg.mp q.nonneg)))

theorem aux_sum (hp : Prior π) (H σ : Fin D → M n n) :
    auxError π H σ = ∑ j, π j*projectorCost (H j) (σ j) := by
  simp only [auxError,projectorCost,mul_sub,mul_one,Finset.sum_sub_distrib,hp.2.2]

theorem aux_inflate (hp : Prior π) (r : IsStarProjection R) (f : Detector S H σ)
    (ep : 0 < ηp) :
    auxError π (fun j => R*H j*R) σ ≤ (1+ηp)*auxError π H σ + (2+1/ηp)*deltaP R π σ := by
  rw [aux_sum hp,aux_sum hp H,deltaP,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h := inflate r (f.2.1 j) (label_complement f j) (f.2.2.2 j) ep
  rw [exterior (f.2.2.2 j) R] at h
  exact (mul_le_mul_of_nonneg_left h (hp.1 j).le).trans_eq (by ring)

theorem game_inflate {ρ : Fin 4 → M n n} (r : IsStarProjection R)
    (state : ∀ i, Density (ρ i)) (f : Detector S H σ) (eg : 0 < ηg) :
    paperCost (R*S*R) ρ ≤ (1+ηg)*paperCost S ρ + (2+1/ηg)*deltaG R ρ := by
  have h := inflate r f.1 (detector_complement f) (avg_density state) eg
  rw [exterior (avg_density state) R] at h
  rwa [← cost_of_mean,← cost_of_mean ρ S]

end
end Birrell.Ten
