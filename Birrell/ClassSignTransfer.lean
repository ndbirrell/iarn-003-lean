module

public import Birrell.ClassSign

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

variable {A O : Matrix ι ι ℂ}

omit [DecidableEq ι] [Fintype ι] in
theorem signed_gram (W : Matrix ι (Fin 4) ℂ) (j : Fin 3) :
    walsh (pureLetters W) j = W * Matrix.diagonal (fun i => (signD j i : ℂ)) * Wᴴ := by
  ext a b
  fin_cases j <;> simp [walsh,pureLetters,Matrix.mul_apply,signD,Fin.sum_univ_succ] <;> ring

omit [DecidableEq ι] [Fintype ι] in
theorem signed_hermitian (W : Matrix ι (Fin 4) ℂ) (j : Fin 3) :
    (walsh (pureLetters W) j).IsHermitian := by
  rw [signed_gram]
  apply Matrix.isHermitian_mul_mul_conjTranspose
  rw [isHermitian_diagonal_iff]
  intro i
  show star ((signD j i : ℝ) : ℂ) = _
  simp

theorem transport_norm {T W : Matrix ι (Fin 4) ℂ} {X : M 4 4}
    (ht : ‖T‖ ≤ 1) (e : T*X=W) (f : Tᴴ*W=X) (j : Fin 3) :
    traceNorm (walsh (pureLetters W) j) = bias X j := by
  have h := signed_hermitian W j
  apply le_antisymm
  · obtain ⟨E,F,ef,g⟩ := attaining_pair h
    rw [← g,← e]
    exact (le_abs_self _).trans (cmp_bound ef.observable ht X j)
  · obtain ⟨U,u⟩ := column_sign X j
    have obs := u.observable.compress (T:=Tᴴ)
      (by rw [Matrix.l2_opNorm_conjTranspose]; exact ht)
    have t := trace_le_traceNorm h obs.bounded
    rw [← compression_pairing] at t
    have r : Tᴴ * walsh (pureLetters W) j * Tᴴᴴ = walsh (colOuter X X) j := by
      change _ = walsh (pureLetters X) j
      rw [signed_gram,signed_gram,← f,conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [r,u.optimal] at t
    exact t

end
end Birrell.Decode.Classify
