module

public import Birrell.TenResults

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Five Monitor

/-- A common signal map with an adjoint on effects. These operational
properties suffice for the handoff reduction, independently of how the
map is implemented. The input dimension is d and the output dimension n. -/
structure Channel (d n : ℕ) where
  push : M d d → M n n
  pull : M n n →ₗ[ℂ] M d d
  state : ∀ {ρ}, Density ρ → Density (push ρ)
  pos : ∀ {E}, E.PosSemidef → (pull E).PosSemidef
  unital : pull 1 = 1
  born : ∀ E ρ, (pull E * ρ).trace = (E * push ρ).trace

variable {n d : ℕ} {ι : Type} [Fintype ι]

def krausPush (K : ι → M n d) (ρ : M d d) := ∑ i, K i * ρ * (K i)ᴴ

def krausPull (K : ι → M n d) : M n n →ₗ[ℂ] M d d where
  toFun E := ∑ i, (K i)ᴴ * E * K i
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' z X := by simp only [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,
    RingHom.id_apply]

theorem kraus_born (K : ι → M n d) (E : M n n) (ρ : M d d) :
    (krausPull K E * ρ).trace = (E * krausPush K ρ).trace := by
  change ((∑ i, (K i)ᴴ * E * K i) * ρ).trace = _
  rw [Matrix.sum_mul,krausPush,Matrix.mul_sum,trace_sum,trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Any finite Kraus family with the trace-preserving normalization
gives such a common channel. -/
def kraus (K : ι → M n d) (h : (∑ i, (K i)ᴴ * K i) = 1) : Channel d n where
  push := krausPush K
  pull := krausPull K
  state := by
    intro ρ r
    constructor
    · exact nonneg_iff_posSemidef.mp
        (Finset.sum_nonneg fun i _ => (r.1.mul_mul_conjTranspose_same (K i)).nonneg)
    · have z : krausPull K 1 = 1 := by
        change (∑ i, (K i)ᴴ * 1 * K i) = 1
        simpa using h
      have b := kraus_born K 1 ρ
      rwa [z, Matrix.one_mul,Matrix.one_mul,r.2,eq_comm] at b
  pos := by
    intro E e
    exact nonneg_iff_posSemidef.mp
      (Finset.sum_nonneg fun i _ => (e.conjTranspose_mul_mul_same (K i)).nonneg)
  unital := by
    change (∑ i, (K i)ᴴ * 1 * K i) = 1
    simpa using h
  born := kraus_born K

end
end Birrell.Cal
