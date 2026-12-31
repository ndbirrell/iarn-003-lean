module

public import Birrell.LemmaFour
public import Birrell.Examples

/-! The comparison game. All letters here have trace one. An exclusion
POVM has four named effects, at least one of which vanishes. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

def NullExclusion (D : Fin 4 → Mat) : Prop :=
  (∀ i, (D i).PosSemidef) ∧ ∑ i, D i = 1 ∧ ∃ i, D i = 0

def matchLoss (ρ D : Fin 4 → Mat) : ℝ :=
  ∑ i, (D i * ρ i).trace.re

def BestThree (ρ : Fin 4 → Mat) (q : ℝ) : Prop :=
  IsLeast {c : ℝ | ∃ P : Mat, IsStarProjection P ∧ P.rank = 3 ∧ paperCost P ρ = c} q

def BestDecoder (ρ : Fin 4 → Mat) (p : ℝ) : Prop :=
  IsGreatest {s : ℝ | ∃ E F : Fin 3 → Mat, (∀ j, BinaryEffects (E j) (F j)) ∧
    paperSuccess ρ E F = s} p

/-- A physical comparison, with the best cost and best decoder for the same
pure letters. The exclusion measurement is simultaneous with both. -/
def ComparisonWitness (ι : Type) [Fintype ι] [DecidableEq ι] (q p : ℝ) : Prop :=
  ∃ ρ D : Fin 4 → Matrix ι ι ℂ, (∀ i, Density (ρ i) ∧ ρ i * ρ i = ρ i) ∧
    BestThree ρ q ∧ BestDecoder ρ p ∧ NullExclusion D ∧ matchLoss ρ D = 0

theorem pairing_nonneg {A B : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨X,hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  rw [hx,star_eq_conjTranspose,← Matrix.mul_assoc,trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (ha.mul_mul_conjTranspose_same X).trace_nonneg).1

theorem loss_nonneg {ρ D : Fin 4 → Mat} (hρ : ∀ i, Density (ρ i)) (hD : NullExclusion D) :
    0 ≤ matchLoss ρ D :=
  Finset.sum_nonneg fun i _ => pairing_nonneg (hD.1 i) (hρ i).1

theorem cost_mem_unit {ρ : Fin 4 → Mat} {P : Mat} (hρ : ∀ i, Density (ρ i))
    (hp : IsStarProjection P) : paperCost P ρ ∈ Set.Icc (0:ℝ) 1 := by
  have aux {R : Mat} (hr : IsStarProjection R) : 0 ≤ (R * ∑ i, ρ i).trace.re := by
    have ps := posSemidef_conjTranspose_mul_self R
    rw [show Rᴴ = R from hr.isSelfAdjoint,show R * R = R from hr.isIdempotentElem] at ps
    rw [Matrix.mul_sum,trace_sum,Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => pairing_nonneg ps (hρ i).1
  have lo := aux hp.one_sub
  have t : (∑ i, ρ i).trace = 4 := by simp [trace_sum, fun i => (hρ i).2]
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,t,Complex.sub_re] at lo
  norm_num at lo
  unfold paperCost
  constructor <;> linarith [aux hp]

end
end Birrell
