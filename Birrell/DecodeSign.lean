module

public import Birrell.DecodeBase

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

theorem column_sign (A : M 4 4) (j : Fin 3) :
    ∃ W, BalancedSign (walsh (colOuter A A) j) W := by
  let pair (i k : Fin 4) : M 4 2 := of fun a => ![A a i,A a k]
  have gram (i k : Fin 4) :
      pair i k * (pair i k)ᴴ = colOuter A A i + colOuter A A k := by
    ext a c : 2
    simp [pair, colOuter, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases j
  · exact balanced_sign (by simp) (pair 0 1) (pair 2 3) (by rw [gram,gram]; rfl)
  · apply balanced_sign (by simp) (pair 0 2) (pair 1 3)
    simp [walsh, gram]; abel
  · apply balanced_sign (by simp) (pair 0 3) (pair 1 2)
    simp [walsh, gram]; abel

theorem column_herm (A : M 4 4) (j : Fin 3) :
    (walsh (colOuter A A) j).IsHermitian := by
  obtain ⟨W,h⟩ := column_sign A j
  obtain ⟨V,d,_,e,_⟩ := h.basis
  rw [e]
  exact spectral_herm _ _

theorem optimal_score {A : M 4 4} (hn : ∀ i, (Aᴴ*A) i i = 1/4) :
    BestDecoder (letters4 A) (1/2 + (∑ j, bias A j)/6) := by
  have form {E F : Fin 3 → M 4 4} (he : ∀ j, BinaryEffects (E j) (F j)) :
      paperSuccess (letters4 A) E F =
      1/2 + (∑ j, ((E j - F j) * walsh (colOuter A A) j).trace.re)/6 := by
    rw [paper_success_eq,binarySuccess,letters4_prior]
    exact born_formula (letters4_trace hn) (fun j => (he j).2.2)
  constructor
  · choose E F he hr using fun j => attaining_pair (column_herm A j)
    exact ⟨E,F,he,by rw [form he]; simp only [hr,bias]⟩
  · rintro _ ⟨E,F,he,rfl⟩
    rw [form he]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      trace_le_traceNorm (column_herm A j) (he j).bounded)
    exact add_le_add le_rfl (div_le_div_of_nonneg_right h (by norm_num))

theorem bias_nn (A : M 4 4) (j) : 0 ≤ bias A j :=
  (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp
    (CFC.abs_nonneg (walsh (colOuter A A) j))).trace_nonneg).1

end
end Birrell.Decode
