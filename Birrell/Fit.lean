module

public import Birrell.Kernel

/-! The B6 case split and the three lines in the adapted pure model.
The qutrit theorem is an explicit argument, used only when all three
rounded observables are full reflections. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

/-- The part of Paper 2, Theorem 3 used by Appendix B. -/
def QutritCeiling : Prop :=
  ∀ (V : M 3 4) (H : Fin 3 → M 3 3), Qutrit V →
    (∀ j, Full (H j)) → projectedScore V H ≤ 7/8

variable {V : M 3 4} {H : Fin 3 → M 3 3} {k : Fin 3 → ℕ}

theorem question_sum (hv : Qutrit V) :
    sqF (center (V*Vᴴ)) + (∑ j, sqF (question V j)) = 2/3 := by
  have h := (rd_parseval V 0 (fun _ => 0) 0 0 (by simp) hv (by simp)
    (by simp) (by simp)).2.1
  have hc (j : Fin 3) : center (question V j) = question V j := by
    simp [center,question_trace hv]
  change (∑ j, sqF (center (question V j))) = _ at h
  simp only [hc] at h
  linarith

theorem centered_bias (hv : Qutrit V) (j : Fin 3) (Y : M 3 3) (hy : Y.IsHermitian) :
    hs (center Y) (question V j) = (Y * question V j).trace.re := by
  rw [hs, center, conjTranspose_sub, hy.eq, conjTranspose_smul, conjTranspose_one,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
    question_trace hv, smul_zero, sub_zero]

theorem vertex_sum (hh : ∀ j, Vertex (H j) (k j)) :
    (∑ j, sqF (center (H j))) = 8 - 2/3*(↑(∑ j, k j) : ℝ) := by
  simp_rw [fun j => (vertex_norm (hh j)).2]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Nat.cast_sum]
  norm_num

theorem many_zero (hv : Qutrit V) (hh : ∀ j, Vertex (H j) (k j)) :
    (6*(projectedScore V H-1/2))^2 ≤ 2/3*(8-2/3*(↑(∑ j, k j) : ℝ)) := by
  have cs := hs_sum_sq_le (fun j => center (H j)) (question V)
  have eq (j : Fin 3) := centered_bias hv j (H j) (vertex_norm (hh j)).1
  simp only [eq] at cs
  have nz : 0 ≤ ∑ j, sqF (center (H j)) := Finset.sum_nonneg fun _ _ => sqF_nonneg _
  have bound : ∑ j, sqF (question V j) ≤ 2/3 := by
    linarith only [question_sum hv, sqF_nonneg (center (V*Vᴴ))]
  unfold projectedScore
  rw [show ∀ a : ℝ, 6*(1/2+a/6-1/2) = a by intro; ring, ← vertex_sum hh, mul_comm]
  exact cs.trans (mul_le_mul_of_nonneg_left bound nz)

private theorem residual_expand (hv : Qutrit V) (j : Fin 3) (Y : M 3 3)
    (hy : Y.IsHermitian) :
    sqF (residual Y (question V j)) = sqF (question V j) -
    3/5*(Y * question V j).trace.re + 9/100*sqF (center Y) := by
  have flip : hs (question V j) (center Y) = hs (center Y) (question V j) := by
    rw [hs,hs, ← Complex.conj_re ((center Y)ᴴ * question V j).trace, ← Complex.star_def,
      ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have eq : residual Y (question V j) =
      question V j + ((-(3/10) : ℝ):ℂ) • center Y := by
    simp [residual, sub_eq_add_neg]
  rw [eq, sqF_add_real, flip, centered_bias hv j Y hy]
  ring

theorem one_zero (hv : Qutrit V) (hh : ∀ j, Vertex (H j) (k j))
    (hk : ∑ j, k j = 1) : RoundedInput 1 (projectedScore V H) := by
  have b := Finset.sum_le_sum (s := Finset.univ) (fun j _ => vertex_residual hv j (hh j))
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Nat.cast_sum, hk, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at b
  have e (j : Fin 3) := residual_expand hv j (H j) (vertex_norm (hh j)).1
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    vertex_sum hh, hk] at b
  norm_num at b
  change (2/15 : ℝ)^2 ≤ 2/3 + 22/3*(3/10)^2 - 12*(3/10)*(projectedScore V H-1/2)
  change (2/15 : ℝ)^2 ≤ 2/3 + 22/3*(3/10)^2 - 12*(3/10)*
    (1/2 + (∑ j, (H j * question V j).trace.re)/6 - 1/2)
  linarith only [b, question_sum hv]

theorem matrix_B6 (h3 : QutritCeiling) (hv : Qutrit V)
    (hh : ∀ j, Vertex (H j) (k j)) :
    projectedScore V H ≤ 7/8 - (↑(∑ j, k j) : ℝ)/90 := by
  have hk : ∑ j, k j ≤ 3 := by
    have hle (j : Fin 3) : k j ≤ 1 := by
      rcases hh j with ⟨h,_⟩|⟨h,_⟩ <;> omega
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hle j)
  apply rounded
  have cs := many_zero hv hh
  have cases : (∑ j, k j) = 0 ∨ (∑ j, k j) = 1 ∨ (∑ j, k j) = 2 ∨ (∑ j, k j) = 3 := by omega
  rcases cases with h|h|h|h
  · rw [h]
    apply h3 V H hv
    intro j
    have z := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    rcases hh j with ⟨_,hf⟩|⟨hk',_⟩
    · exact hf
    · omega
  · rw [h]
    exact one_zero hv hh h
  · rw [h] at cs ⊢
    norm_num [RoundedInput] at cs ⊢
    linarith
  · rw [h] at cs ⊢
    norm_num [RoundedInput] at cs ⊢
    linarith

theorem projected_deficit (h3 : QutritCeiling) (hv : Qutrit V) (R : Readout) :
    projectedScore V R.F ≤ 7/8 - defect R/180 := by
  obtain ⟨Y,l,hh,est⟩ := round_three R V
  linarith only [matrix_B6 h3 hv hh, est]

/-- All three inequalities for the adapted 3+1 pure model. -/
theorem pure_fit (h3 : QutritCeiling) {U : M 3 4} {b : M 1 4}
    (h : UnitColumns U b) (cross : U * bᴴ = 0) (R : Readout) :
    Lines (score U b R.obs) (cost b) := by
  obtain ⟨a,c,_⟩ := matrix_lines h cross R
  refine ⟨a,c,?_⟩
  have hs : Real.sqrt (cost b * defect R) ≤ 15*cost b + defect R/60 := by
    rw [Real.sqrt_mul (cost_nonneg b)]
    linarith only [sq_nonneg (Real.sqrt (defect R) - 30*Real.sqrt (cost b)),
      Real.sq_sqrt (defect_nn R), Real.sq_sqrt (cost_nonneg b)]
  linarith only [matrix_B5 h cross R, projected_deficit h3 (project_spec h).1 R, hs]
end
end Birrell
