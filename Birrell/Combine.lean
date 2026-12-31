module

public import Birrell.Base

/-! Appendix B, from the trace, Parseval and diagonal estimates to the
two shallow affine bounds. -/

@[expose] public section
set_option autoImplicit false
namespace Birrell
noncomputable section
open Matrix

private def hsCoord {m n : ℕ} (B : Fin 3 → M m n)
    (i : Fin 3 × Fin n × Fin m × Bool) : ℝ :=
  let b := B i.1 i.2.2.1 i.2.1
  if i.2.2.2 then b.re else b.im

private theorem hs_sum_eq {m n : ℕ} (B C : Fin 3 → M m n) :
    ∑ j, hs (B j) (C j) = ∑ i, hsCoord B i * hsCoord C i := by
  simp [hs_entries, Complex.mul_re, Fintype.sum_prod_type, hsCoord]

/-- Cauchy–Schwarz over all questions and both parts of each complex entry. -/
theorem hs_sum_sq_le {m n : ℕ} (B C : Fin 3 → M m n) :
    (∑ j, hs (B j) (C j))^2 ≤ (∑ j, sqF (B j)) * ∑ j, sqF (C j) := by
  unfold sqF
  rw [hs_sum_eq B C, hs_sum_eq B B, hs_sum_eq C C]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (hsCoord B) (hsCoord C)

/-- Apply Cauchy–Schwarz separately to the three terms of the trace bound
and feed the resulting squares to the scalar estimates. -/
theorem block_estimates (p q x e : ℝ) (g : Fin 3 → ℝ) (F A : Fin 3 → M 3 3)
    (K X : Fin 3 → M 3 1) (hx : 0 ≤ x)
    (success : 6*(p-1/2) ≤ ∑ j, (-(4/3)*g j*(A j).trace.re +
      hs (center (F j)) (center (A j)) + 2*hs (K j) (X j)))
    (fk : ∀ j, sqF (K j) = 1-(g j)^2)
    (ff : ∀ j, sqF (center (F j)) = 2+2/3*(g j)^2)
    (ta : ∑ j, ((A j).trace.re)^2 = 3*x^2)
    (aa : ∑ j, sqF (center (A j)) = 2/3*(1-q)^2 + 2*x^2 - e)
    (xx : ∑ j, sqF (X j) = q*(1-q) - 3*x^2)
    (diag : (1-4*q)^2*x^2 ≤ 12*q^2*e) :
    ∃ w : Shallow p q, w.x = x ∧ w.e = e := by
  let s := Real.sqrt ((∑ j, (g j)^2) / 3)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hg : ∑ j, (g j)^2 = 3*s^2 := by
    unfold s
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hk : ∑ j, sqF (K j) = 3*(1-s^2) := by
    simp_rw [fk]
    rw [Finset.sum_sub_distrib, hg]
    norm_num
    ring
  have hf : ∑ j, sqF (center (F j)) = 6+2*s^2 := by
    simp_rw [ff]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hg]
    norm_num
    ring
  have htr : -(∑ j, g j*(A j).trace.re) ≤ 3*s*x := by
    have ht := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g (fun j => (A j).trace.re)
    rw [hg, ta] at ht
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [ht]
  have hy := hs_sum_sq_le (fun j => center (F j)) (fun j => center (A j))
  have hz := hs_sum_sq_le K X
  rw [hf] at hy
  rw [hk] at hz
  have hk0 : 0 ≤ ∑ j, sqF (K j) := Finset.sum_nonneg fun j _ => sqF_nonneg (K j)
  let w : Shallow p q := {
    s := s
    x := x
    e := e
    A := ∑ j, sqF (center (A j))
    X := ∑ j, sqF (X j)
    y := ∑ j, hs (center (F j)) (center (A j))
    z := 2 * ∑ j, hs (K j) (X j)
    diag := diag
    retained := aa.le
    cross := xx.le
    y_sq := hy
    z_sq := by linarith only [hz]
    A_nn := Finset.sum_nonneg fun j _ => sqF_nonneg _
    X_nn := Finset.sum_nonneg fun j _ => sqF_nonneg _
    s_sq := by linarith only [hk, hk0]
    success := by
      simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at success
      linarith only [success, htr]
  }
  exact ⟨w, rfl, rfl⟩

end
end Birrell
