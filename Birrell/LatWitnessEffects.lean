module

public import Birrell.LatWitnessKet
public import Birrell.LatWitnessPad

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat.Trine
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


open scoped ComplexConjugate
local notation "Mat" => M 3 3
set_option maxHeartbeats 1200000

def edge := letter 0 0 1 0
def pl : Mat := 1 - edge

theorem plane : IsStarProjection pl ∧ pl.rank=2 := by
  have e : IsStarProjection edge := by
    refine ⟨?_,(outer_pos _).isHermitian⟩
    change edge * edge = edge
    rw [edge,letter,outer,vecMulVec_mul_vecMulVec,pair_same]
    norm_num
  have q := e.one_sub
  refine ⟨q,?_⟩
  have t := projection_rank_trace q
  rw [trace_sub,trace_one,show edge.trace = 1 from
    (letter_density (a:=0) (b:=0) (c:=1) (by norm_num) 0).2] at t
  norm_num at t
  exact_mod_cast t.symm

theorem edge_pair (a b c : ℝ) (i : Fin 3) :
    (edge * letter a b c i).trace = ↑(c^2) := by
  rw [edge,letter,letter,outer_trace,pair,pair]
  simp [show phase 0 = 1 by rfl]
  linear_combination (c:ℂ)^2 * phase_unit i

def answer (m n : ℝ) (j : Fin 3) : Mat :=
  letter m n 0 j + (1/2:ℂ) • edge

theorem answers {m n : ℝ} (h : m^2+n^2=1) (j : Fin 3) :
    BinaryEffects (answer m n j) (answer n (-m) j) := by
  have d (v w : ℝ) : (answer v w j).PosSemidef :=
    (outer_pos _).add ((outer_pos _).smul (by simp))
  refine ⟨d m n,d n (-m),?_⟩
  have b : (m:ℂ)^2+(n:ℂ)^2=1 := by exact_mod_cast h
  ext i k : 2
  fin_cases i <;> fin_cases k <;>
    simp [answer,edge,letter,outer,ket,vecMulVec,show phase 0=1 by rfl]
  all_goals first | ring1 | linear_combination b |
    linear_combination phase_unit j + (phase j * conj (phase j)) * b

def avoid (i : Fin 3) : Mat := (1/3:ℂ) • letter 1 (-1) (-1) i
def excl : Fin 4 → Mat := ![0,avoid 0,avoid 1,avoid 2]

private theorem phases : phase 0 + phase 1 + phase 2 = 0 ∧
    phase 0^2 + phase 1^2 + phase 2^2 = 0 := by
  have r := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  constructor <;> apply Complex.ext <;> norm_num [phase,Complex.mul_re,Complex.mul_im,sq] <;> nlinarith

theorem exclusion : NullExclusion excl := by
  refine ⟨?_,?_,0,rfl⟩
  · have p (i) : (avoid i).PosSemidef :=
      (outer_pos _).smul (by simp)
    intro i
    fin_cases i
    · exact PosSemidef.zero
    · exact p 0
    · exact p 1
    · exact p 2
  · rw [Fin.sum_univ_four]
    have e := congrArg (conj : ℂ → ℂ) phases.1
    have f := congrArg (conj : ℂ → ℂ) phases.2
    simp only [map_add,map_zero,map_pow] at e f
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      simp [excl,avoid,letter,ket,outer,vecMulVec]
    all_goals first | ring1 | linear_combination -1/3 * phases.1 |
      linear_combination -1/3 * e | linear_combination 1/3 * phases.2 |
      linear_combination 1/3 * f |
      linear_combination 1/3 * phase_unit 0 + 1/3 * phase_unit 1 + 1/3 * phase_unit 2

end
end Birrell.Lat.Trine
