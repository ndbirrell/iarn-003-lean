module

public import Birrell.DecodeBase
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Paper 2, classical comparison before Theorem 3. Each coordinate is the
probability of answering + at one input and one binary question. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Trit
noncomputable section

abbrev Table := Fin 4 → Fin 3 → ℝ
abbrev Encoder := Fin 4 → Fin 3
abbrev Decoder := Fin 3 → Fin 3 → Bool

theorem table_dimension : Module.finrank ℝ Table = 12 := by
  unfold Table
  rw [Module.finrank_pi_fintype]
  simp

theorem sign_value (j : Fin 3) (i : Fin 4) :
    Decode.signD j i = 1 ∨ Decode.signD j i = -1 := by
  fin_cases j <;> fin_cases i <;> norm_num [Decode.signD]

def play (a : Encoder) (b : Decoder) : Table :=
  fun i j => if b (a i) j then 1 else 0

def vertices : Set Table := Set.range (fun x : Encoder × Decoder => play x.1 x.2)

def poly := convexHull ℝ vertices

theorem vertices_finite : vertices.Finite := Set.finite_range _

theorem play_mem (a : Encoder) (b : Decoder) : play a b ∈ poly :=
  subset_convexHull ℝ vertices ⟨(a, b), rfl⟩

def col (j : Fin 3) (P : Table) : ℝ := ∑ i, Decode.signD j i * P i j

theorem col_add (j : Fin 3) (P Q : Table) : col j (P + Q) = col j P + col j Q := by
  simp [col, mul_add, Finset.sum_add_distrib]

theorem col_smul (j : Fin 3) (r : ℝ) (P : Table) : col j (r • P) = r * col j P := by
  simp [col, Finset.mul_sum, mul_left_comm]

def W : Table →ₗ[ℝ] ℝ where
  toFun P := ∑ j, col j P
  map_add' P Q := by simp [col_add, Finset.sum_add_distrib]
  map_smul' r P := by simp [col_smul, Finset.mul_sum]

theorem W_apply (P : Table) : W P = ∑ j, col j P := rfl

/-- Uniform probability of answering the requested sign correctly. -/
def success (P : Table) : ℝ :=
  (∑ i, ∑ j, if Decode.signD j i = 1 then P i j else 1 - P i j) / 12

def face : Set Table := {P ∈ poly | W P = 4}

def unitEntry (i : Fin 4) (j : Fin 3) : Table :=
  fun k m => if k = i ∧ m = j then 1 else 0

def edge (i l : Fin 4) (j : Fin 3) := unitEntry i j + unitEntry l j

end
end Birrell.Trit
