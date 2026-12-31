module

public import Birrell.LatDefs
public import Birrell.Combine
public import Birrell.MixedRefinement

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}
local notation "Mat" => M d d

def avg (A : Fin 4 → Mat) : Mat := (1/4:ℂ) • ∑ i, A i

def part (A : Fin 4 → Mat) (j : Fin 3) : Mat := (1/4:ℂ) • walsh A j

def tint (t : Fin 4 → ℝ) (σ : Fin 4 → Mat) (i : Fin 4) := (t i : ℂ) • σ i

structure Projected (ρ : Fin 4 → Mat) (P : Mat) (σ : Fin 4 → Mat) (t : Fin 4 → ℝ) (q : ℝ) : Prop where
  plane : IsStarProjection P
  rank : P.rank = 2
  dens : ∀ i, Density (ρ i)
  pureR : ∀ i, ρ i * ρ i = ρ i
  tn : ∀ i, 0 ≤ t i
  tle : ∀ i, t i ≤ 1
  cost : ∑ i, t i = 4*q
  exterior : ∀ i, ((1-P)*ρ i).trace.re = t i
  normed : ∀ i, Density (σ i)
  pureS : ∀ i, σ i * σ i = σ i
  inside : ∀ i, P*σ i = σ i
  compress : ∀ i, P*ρ i*P = ((1-t i:ℝ):ℂ) • σ i

theorem frob_nn {m n : ℕ} (A : M m n) : 0 ≤ sqF A :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg).1

theorem frob_cs {m n : ℕ} (A B : M m n) : hs A B ^ 2 ≤ sqF A * sqF B := by
  have h := hs_sum_sq_le (fun _ => A) (fun _ => B)
  simp only [Fin.sum_univ_three] at h
  linarith

theorem star_pos {P : Mat} (h : IsStarProjection P) : P.PosSemidef := by
  have n := posSemidef_conjTranspose_mul_self P
  rwa [show Pᴴ = P from h.isSelfAdjoint,show P*P=P from h.isIdempotentElem] at n

theorem right_fixed {A P : Mat} (a : A.IsHermitian) (p : P.IsHermitian) (h : P*A=A) :
    A*P=A := by
  have r := congrArg Matrix.conjTranspose h
  rwa [conjTranspose_mul,a.eq,p.eq] at r

end
end Birrell.Lat
