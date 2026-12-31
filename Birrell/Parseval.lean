module

public import Birrell.Base

/-! Appendix B, equation (B3). The preparation columns already include
the factor 1/2, so the outer products include the averaging weight 1/4. -/

@[expose] public section
set_option autoImplicit false
open Matrix

namespace Birrell

/-- The three nonconstant characters in binary lexicographic order. -/
def walsh {α : Type*} [AddCommGroup α] (Z : Fin 4 → α) : Fin 3 → α :=
  ![Z 0 + Z 1 - (Z 2 + Z 3), Z 0 - Z 1 + (Z 2 - Z 3), Z 0 - Z 1 - (Z 2 - Z 3)]

def colOuter {m n : ℕ} (U : M m 4) (V : M n 4) (i : Fin 4) : M m n :=
  of fun a b => U a i * star (V b i)

section
variable {m n : ℕ}

theorem sum_colOuter (U : M m 4) (V : M n 4) :
    ∑ i, colOuter U V i = U * Vᴴ := by
  ext a b : 2
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, colOuter, of_apply, conjTranspose_apply]

theorem colOuter_trace (U : M m 4) (i : Fin 4) :
    (colOuter U U i).trace = ↑(∑ a, Complex.normSq (U a i)) := by
  simp only [trace, diag_apply, colOuter, of_apply, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_sum]

theorem colOuter_sqF (U : M m 4) (V : M n 4) (i : Fin 4) :
    sqF (colOuter U V i) =
      (∑ a, Complex.normSq (U a i)) * (∑ b, Complex.normSq (V b i)) := by
  rw [sqF_entries, Finset.mul_sum]
  simp only [colOuter, of_apply, map_mul, Complex.star_def, Complex.normSq_conj,
    Finset.sum_mul]

private theorem parallelogram (A B : M m n) :
    sqF (A + B) + sqF (A - B) = 2 * sqF A + 2 * sqF B := by
  simp only [sqF, hs, conjTranspose_add, conjTranspose_sub, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, trace_add, trace_sub,
    Complex.add_re, Complex.sub_re]
  ring

/-- Four-point matrix Parseval, retaining the constant component on the right. -/
theorem walsh_parseval (Z : Fin 4 → M m n) :
    ∑ j, sqF (walsh Z j) = 4 * (∑ i, sqF (Z i)) - sqF (∑ i, Z i) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_four, add_assoc (Z 0 + Z 1)]
  change sqF (Z 0 + Z 1 - (Z 2 + Z 3)) + sqF (Z 0 - Z 1 + (Z 2 - Z 3)) +
    sqF (Z 0 - Z 1 - (Z 2 - Z 3)) = _
  linear_combination
    parallelogram (Z 0 + Z 1) (Z 2 + Z 3) +
    parallelogram (Z 0 - Z 1) (Z 2 - Z 3) +
    2 * parallelogram (Z 0) (Z 1) + 2 * parallelogram (Z 2) (Z 3)

end

private theorem center_add' (A B : M 3 3) :
    center (A + B) = center A + center B := by
  simp only [center, trace_add, add_div, add_smul]
  abel

private theorem center_sub' (A B : M 3 3) :
    center (A - B) = center A - center B := by
  simp only [center, trace_sub, sub_div, sub_smul]
  abel

theorem walsh_center_parseval (Z : Fin 4 → M 3 3) :
    ∑ j, sqF (center (walsh Z j)) =
      4 * (∑ i, sqF (center (Z i))) - sqF (center (∑ i, Z i)) := by
  have h := walsh_parseval (fun i => center (Z i))
  simp [Fin.sum_univ_three, Fin.sum_univ_four, walsh, center_add', center_sub'] at h ⊢
  exact h

private theorem center_trace_sqF (A : M 3 3) (r : ℝ) (h : A.trace = ↑r) :
    sqF (center A) = sqF A - r^2 / 3 := by
  simp only [sqF, hs, center, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.one_mul, trace_sub, trace_smul, trace_conjTranspose, trace_one,
    Fintype.card_fin, smul_eq_mul, h]
  norm_num [Complex.star_def, Complex.mul_re, Complex.mul_im, div_eq_mul_inv]
  ring

theorem colOuter_center_sqF (U : M 3 4) (i : Fin 4) :
    sqF (center (colOuter U U i)) = 2/3 * (∑ a, Complex.normSq (U a i)) ^ 2 := by
  rw [center_trace_sqF _ _ (colOuter_trace U i), colOuter_sqF]
  ring

/-- The simultaneous identities hold for pure preparations split into the
retained three rows and the discarded row. The zero cross block is needed
only for the last identity. -/
theorem rd_parseval (U : M 3 4) (b : M 1 4) (t : Fin 4 → ℝ) (q x : ℝ)
    (ht : ∀ i, t i = 4 * Complex.normSq (b 0 i))
    (hn : ∀ i, (∑ a, Complex.normSq (U a i)) + Complex.normSq (b 0 i) = 1/4)
    (hcross : U * bᴴ = 0)
    (hq : (∑ i, t i) / 4 = q)
    (hx : (∑ i, (t i-q)^2) / 4 = 3 * x^2) :
    (∑ j, (walsh (colOuter U U) j).trace.re ^ 2) = 3 * x^2 ∧
    (∑ j, sqF (center (walsh (colOuter U U) j))) =
      2/3 * (1-q)^2 + 2*x^2 - sqF (center (U * Uᴴ)) ∧
    (∑ j, sqF (walsh (colOuter U b) j)) = q*(1-q) - 3*x^2 := by
  have hu (i : Fin 4) : (∑ a, Complex.normSq (U a i)) = (1 - t i)/4 := by
    linear_combination hn i + ht i / 4
  have hb (i : Fin 4) : Complex.normSq (b 0 i) = t i / 4 := by
    linear_combination -ht i / 4
  rw [Fin.sum_univ_four] at hq hx
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_three, walsh, trace_add, trace_sub, colOuter_trace, hu]
    linear_combination hx - ((t 0 + t 1 + t 2 + t 3)/4 - q) * hq
  · rw [walsh_center_parseval, sum_colOuter]
    simp only [colOuter_center_sqF, hu, Fin.sum_univ_four]
    linear_combination 2/3 * hx + (4/3 * (q - 1)) * hq
  · rw [walsh_parseval, sum_colOuter, hcross, show sqF (0 : M 3 1) = 0 by simp [sqF, hs]]
    simp only [colOuter_sqF, hu, Fin.sum_univ_one, hb, Fin.sum_univ_four]
    linear_combination -hx + (1 - 2*q) * hq

end Birrell
