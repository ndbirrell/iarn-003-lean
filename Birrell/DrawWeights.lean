module

public import Birrell.SpectralSign

/-! A product distribution draws all four pure preparations before the
input is known. Its marginal for a fixed letter gives the required average. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell

theorem draw_total {ι : Type} [Fintype ι] (w : Fin 4 → ι → ℝ)
    (hw : ∀ i, ∑ a, w i a = 1) :
    (∑ x : Fin 4 → ι, ∏ i, w i (x i)) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ => ι) w]
  simp [hw]

theorem draw_marginal {ι : Type} [Fintype ι] (w : Fin 4 → ι → ℝ)
    (hw : ∀ i, ∑ a, w i a = 1) (k : Fin 4) (g : ι → ℂ) :
    (∑ x : Fin 4 → ι, (↑(∏ i, w i (x i)) : ℂ) * g (x k)) = ∑ a, (w k a : ℂ) * g a := by
  let f := fun (i : Fin 4) (a : ι) => (w i a : ℂ) * if i = k then g a else 1
  have factor (x : Fin 4 → ι) :
      (∏ i, f i (x i)) = (↑(∏ i, w i (x i)) : ℂ) * g (x k) := by
    unfold f
    rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
    simp
  simp_rw [← factor]
  rw [← Fintype.prod_sum (κ := fun _ => ι) f, Finset.prod_eq_single k]
  · simp [f]
  · intro i _ hi
    simp [f, hi, ← Complex.ofReal_sum, hw]
  · simp

end Birrell
