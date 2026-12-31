module

public import Birrell.Game

/-! Appendix B5. Normalise each retained column, with a defined fallback
for zero columns. Compare the actual readout with its compression. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

/-- A tuple of qutrit columns divided by two. -/
def Qutrit (V : M 3 4) : Prop := UnitColumns V 0

def projectedScore (V : M 3 4) (F : Fin 3 → M 3 3) : ℝ :=
  1/2 + (∑ j, (F j * walsh (colOuter V V) j).trace.re)/6

def normalise (v : Fin 3 → ℂ) (a : ℝ) : Fin 3 → ℂ :=
  fun j => if a = 0 then (if j = 0 then 1/2 else 0)
    else ((Real.sqrt a : ℂ)⁻¹) * v j

theorem normalise_spec (v : Fin 3 → ℂ) (a : ℝ)
    (hn : ∑ j, Complex.normSq (v j) = a/4) :
    (∑ j, Complex.normSq (normalise v a j)) = 1/4 ∧
    ∀ j k, v j * star (v k) =
      (a : ℂ) * (normalise v a j * star (normalise v a k)) := by
  have ha : 0 ≤ a := by
    have hh : 0 ≤ ∑ j, Complex.normSq (v j) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    linarith
  by_cases hz : a = 0
  · have zero (j : Fin 3) : v j = 0 := by
      apply Complex.normSq_eq_zero.mp
      have z := Finset.single_le_sum (s := Finset.univ) (f := fun i => Complex.normSq (v i))
        (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
      linarith [Complex.normSq_nonneg (v j)]
    constructor
    · norm_num [normalise, hz, Fin.sum_univ_succ, Complex.normSq_apply]
    · simp [zero, hz]
  · have hr := Real.sq_sqrt ha
    have hnz : (Real.sqrt a : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2
      (lt_of_le_of_ne ha (Ne.symm hz))).ne'
    constructor
    · have hsq : Complex.normSq ((Real.sqrt a : ℂ)⁻¹) = a⁻¹ := by
        rw [map_inv₀, Complex.normSq_apply]
        simp [← pow_two, hr]
      simp only [normalise, ite_eq_right hz, map_mul, hsq, ← Finset.mul_sum, hn]
      field_simp
    · intro j k
      simp only [normalise, ite_eq_right hz, star_mul', star_inv₀, Complex.star_def,
        Complex.conj_ofReal]
      have hca : (a : ℂ) = (Real.sqrt a : ℂ)^2 := by exact_mod_cast hr.symm
      rw [hca]
      field_simp

def project (U : M 3 4) (b : M 1 4) : M 3 4 :=
  of fun j i => normalise (fun k => U k i) (1 - pop b i) j

variable {U V : M 3 4} {b : M 1 4}

theorem project_spec (h : UnitColumns U b) :
    Qutrit (project U b) ∧
    ∀ i, colOuter U U i = ((1 - pop b i : ℝ) : ℂ) •
      colOuter (project U b) (project U b) i := by
  have hh (i : Fin 4) := normalise_spec (fun k => U k i) (1 - pop b i)
    (by unfold pop; linarith only [h i])
  constructor
  · intro i
    simpa [project] using (hh i).1
  · intro i
    ext j k : 2
    exact (hh i).2 j k

def evalBlock (F A : M 3 3) : ℝ := (F * A).trace.re

def shift (R : Readout) (j : Fin 3) : M 3 3 :=
  R.F j - (R.g j : ℂ) • (1 : M 3 3)

theorem eval_shift (R : Readout) (j : Fin 3) (A : M 3 3) :
    evalBlock (shift R j) A = evalBlock (R.F j) A - R.g j*A.trace.re := by
  simp [evalBlock, shift, Matrix.sub_mul, trace_smul, Complex.mul_re]

theorem cross_split (R : Readout) (j : Fin 3) (A : M 3 3) (X : M 3 1) :
    (R.obs j * signedBlock A X).trace.re =
      evalBlock (shift R j) A + 2*hs (R.K j) X := by
  have cross : (R.K j * Xᴴ).trace.re = ((R.K j)ᴴ * X).trace.re := by
    rw [trace_mul_comm, ← Complex.conj_re ((R.K j)ᴴ * X).trace, ← Complex.star_def,
      ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [eval_shift, Readout.obs, reflectionBlock, signedBlock, fromBlocks_multiply,
    trace_fromBlocks, trace_add, trace_add, Matrix.smul_mul, Matrix.one_mul,
    trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, trace_one, Fintype.card_fin]
  norm_num [evalBlock, hs, Complex.mul_re, cross]
  ring

theorem qutrit_trace (h : Qutrit V) (i : Fin 4) :
    (colOuter V V i).trace = 1/4 := by
  have hh := h i
  simp at hh
  rw [colOuter_trace, hh]
  norm_num

theorem qutrit_eval (h : Qutrit V) (R : Readout) (j : Fin 3) (i : Fin 4) :
    |evalBlock (R.F j) (colOuter V V i)| ≤ 1/4 := by
  have hp : prep V 0 i = fromBlocks (colOuter V V i) (0 : M 3 1)
      (0 : M 1 3) (0 : M 1 1) := by
    ext (a | a) (c | c) : 2 <;> simp [prep, ket, Matrix.mul_apply, colOuter]
  have hh := bias_letter h R j i
  rw [hp, Readout.obs, reflectionBlock, fromBlocks_multiply, trace_fromBlocks] at hh
  simpa [evalBlock, abs_le] using hh

theorem g_bound (R : Readout) (j : Fin 3) : (R.g j)^2 ≤ 1 := by
  have hh := (block_norms (R.herm j) (R.balance j) (R.refl j)).1
  linarith only [hh, sqF_nonneg (R.K j)]

private theorem letter_loss (h : UnitColumns U b) (R : Readout) (j : Fin 3) (i : Fin 4) :
    |evalBlock (shift R j) (colOuter U U i) -
      evalBlock (shift R j) (colOuter (project U b) (project U b) i)| ≤ pop b i/2 := by
  obtain ⟨hv, hp⟩ := project_spec h
  have he := abs_le.mp (qutrit_eval hv R j i)
  have hg : -1 ≤ R.g j ∧ R.g j ≤ 1 := by constructor <;> nlinarith [g_bound R j]
  have ha : |evalBlock (shift R j) (colOuter (project U b) (project U b) i)| ≤ 1/2 := by
    rw [eval_shift, qutrit_trace hv, abs_le]
    norm_num
    constructor <;> linarith
  have scl (Y A : M 3 3) (r : ℝ) :
      evalBlock Y ((r : ℂ) • A) = r*evalBlock Y A := by
    simp [evalBlock, trace_smul, Complex.mul_re]
  have nn : 0 ≤ pop b i := mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  rw [hp, scl, sub_mul, one_mul, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul,
    abs_of_nonneg nn]
  linarith only [mul_le_mul_of_nonneg_left ha nn]

private theorem walsh_eval (Y : M 3 3) (Z : Fin 4 → M 3 3) (j : Fin 3) :
    evalBlock Y (walsh Z j) = walsh (fun i => evalBlock Y (Z i)) j := by
  fin_cases j <;> simp [evalBlock, walsh, Matrix.mul_add, Matrix.mul_sub]

private theorem walsh_loss (a b t : Fin 4 → ℝ) (h : ∀ i, |a i - b i| ≤ t i/2) (j : Fin 3) :
    walsh a j ≤ walsh b j + 2*((∑ i, t i)/4) := by
  have h₀ := abs_le.mp (h 0)
  have h₁ := abs_le.mp (h 1)
  have h₂ := abs_le.mp (h 2)
  have h₃ := abs_le.mp (h 3)
  fin_cases j <;> simp [walsh, Fin.sum_univ_succ] <;> linarith

theorem diagonal_loss (h : UnitColumns U b) (R : Readout) (j : Fin 3) :
    evalBlock (shift R j) (walsh (colOuter U U) j) ≤
    evalBlock (R.F j) (walsh (colOuter (project U b) (project U b)) j) + 2*cost b := by
  let V := project U b
  have hv : Qutrit V := (project_spec h).1
  have hz : (walsh (colOuter V V) j).trace = 0 := by
    fin_cases j <;> simp [walsh, trace_sub, trace_add, qutrit_trace hv]
  have eq : evalBlock (shift R j) (walsh (colOuter V V) j) =
      evalBlock (R.F j) (walsh (colOuter V V) j) := by
    rw [eval_shift, hz]; simp
  change _ ≤ evalBlock (R.F j) (walsh (colOuter V V) j) + _
  rw [← eq, walsh_eval, walsh_eval]
  exact walsh_loss _ _ (pop b) (letter_loss h R j) j

def defect (R : Readout) : ℝ := ∑ j, sqF (R.K j)

theorem defect_nn (R : Readout) : 0 ≤ defect R :=
  Finset.sum_nonneg fun _ _ => sqF_nonneg _

theorem cross_loss (h : UnitColumns U b) (cross : U * bᴴ = 0) (R : Readout) :
    (∑ j, hs (R.K j) (walsh (colOuter U b) j)) ≤ Real.sqrt (cost b * defect R) := by
  have hh := hs_sum_sq_le R.K (walsh (colOuter U b))
  have xx := (rd_parseval U b (pop b) (cost b) (spread b)
    (fun _ => rfl) h cross rfl (spread_eq b)).2.2
  have hx : (∑ j, sqF (walsh (colOuter U b) j)) ≤ cost b := by
    linarith only [xx, sq_nonneg (spread b), sq_nonneg (cost b)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_comm]
  exact hh.trans (mul_le_mul_of_nonneg_left hx (defect_nn R))

/-- Appendix B, equation B5, with no assumption about the projected score. -/
theorem matrix_B5 (h : UnitColumns U b) (cross : U * bᴴ = 0) (R : Readout) :
    score U b R.obs ≤ projectedScore (project U b) R.F + cost b +
      Real.sqrt (cost b * defect R) / 3 := by
  have per (j : Fin 3) :
      (R.obs j * walsh (prep U b) j).trace.re ≤
      ((R.F j * walsh (colOuter (project U b) (project U b)) j).trace.re + 2*cost b) +
        2*hs (R.K j) (walsh (colOuter U b) j) := by
    rw [signed_means h, cross_split]
    exact add_le_add_left (diagonal_loss h R j) _
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun j _ => per j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at tot
  norm_num at tot
  unfold score projectedScore
  linarith only [tot, cross_loss h cross R]

end
end Birrell
