module

public import Birrell
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

abbrev M (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

def hs {m n : ℕ} (B C : M m n) : ℝ := (Bᴴ * C).trace.re
def sqF {m n : ℕ} (B : M m n) : ℝ := hs B B
def center (A : M 3 3) : M 3 3 := A - (A.trace / 3 : ℂ) • (1 : M 3 3)

theorem hs_entries {m n : ℕ} (B C : M m n) :
    hs B C = ∑ j, ∑ i, (star (B i j) * C i j).re := by
  simp only [hs, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]

theorem sqF_entries {m n : ℕ} (A : M m n) :
    sqF A = ∑ j, ∑ i, Complex.normSq (A i j) := by
  simp only [sqF, hs_entries, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re]

theorem sqF_nonneg {m n : ℕ} (A : M m n) : 0 ≤ sqF A := by
  rw [sqF_entries]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

end
end Birrell
