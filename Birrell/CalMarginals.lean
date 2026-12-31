module

public import Birrell.TenResults

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}


local notation "Bit" => Fin 2
local notation "Mat" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def first (X : Mat) : M 2 2 := fun i j => ∑ k, X (i,k) (j,k)
def second (X : Mat) : M 2 2 := fun i j => ∑ k, X (k,i) (k,j)

/-- The two parity encodings have identical individual marginals.
The joint receiver recovers the encoded bit with certainty. -/
theorem same_marginals :
    ∃ ρ σ E F : Mat, Density ρ ∧ Density σ ∧ first ρ = first σ ∧
      second ρ = second σ ∧ BinaryEffects E F ∧
      (E*ρ).trace = 1 ∧ (F*σ).trace = 1 := by
  let q : (Bit × Bit) → ℂ := fun i => if i.1=i.2 then 1 else 0
  let r : (Bit × Bit) → ℂ := fun i => if i.1=i.2 then 0 else 1
  let a : (Bit × Bit) → ℂ := fun i => q i / 2
  let b : (Bit × Bit) → ℂ := fun i => r i / 2
  have hq (i) : 0 ≤ q i := by unfold q; split <;> simp
  have hr (i) : 0 ≤ r i := by unfold r; split <;> simp
  refine ⟨Matrix.diagonal a,Matrix.diagonal b,Matrix.diagonal q,Matrix.diagonal r,
    ⟨posSemidef_diagonal_iff.mpr fun i => div_nonneg (hq i) (by norm_num),?_⟩,
    ⟨posSemidef_diagonal_iff.mpr fun i => div_nonneg (hr i) (by norm_num),?_⟩,
    ?_,?_,⟨posSemidef_diagonal_iff.mpr hq,posSemidef_diagonal_iff.mpr hr,?_⟩,?_,?_⟩
  · norm_num [trace_diagonal,Fintype.sum_prod_type,Fin.sum_univ_two,a,q]
  · norm_num [trace_diagonal,Fintype.sum_prod_type,Fin.sum_univ_two,b,r]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [first,Fin.sum_univ_two,diagonal_apply,a,b,q,r]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [second,Fin.sum_univ_two,diagonal_apply,a,b,q,r]
  · ext i j
    by_cases e : i=j
    · subst j
      simp only [Matrix.add_apply,diagonal_apply_eq,Matrix.one_apply_eq,q,r]
      split <;> simp
    · simp [e]
  · norm_num [diagonal_mul_diagonal,trace_diagonal,Fintype.sum_prod_type,Fin.sum_univ_two,a,q]
  · norm_num [diagonal_mul_diagonal,trace_diagonal,Fintype.sum_prod_type,Fin.sum_univ_two,b,r]

end
end Birrell.Cal
