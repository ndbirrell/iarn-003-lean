module

public import Birrell.Rounding
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! A full qutrit reflection picks one of the two pairs in the question.
That pair has a common orthogonal direction, even for coincident states. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

def question (V : M 3 4) := walsh (colOuter V V)

theorem question_trace {V : M 3 4} (hv : Qutrit V) (j : Fin 3) :
    (question V j).trace = 0 := by
  fin_cases j <;> simp [question, walsh, trace_sub, trace_add, qutrit_trace hv]

theorem pair_singular (V : M 3 4) (j : Fin 3) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (V * Vᴴ + (s : ℂ) • question V j).det = 0 := by
  have pair (a b : Fin 4) :
      ((2 : ℂ) • (colOuter V V a + colOuter V V b)).det = 0 := by
    let T : M 3 2 := of fun i k => ![V i a, V i b] k
    have ht : colOuter V V a + colOuter V V b = T*Tᴴ := by
      ext i k : 2
      simp [T, Matrix.mul_apply, Fin.sum_univ_two, colOuter]
    rw [ht, det_smul]
    suffices (T*Tᴴ).det = 0 by rw [this,mul_zero]
    by_contra h
    have hh := (rank_mul_le_left T Tᴴ).trans (rank_le_card_width T)
    rw [rank_of_det_ne_zero h] at hh
    norm_num at hh
  rw [← sum_colOuter]
  simp only [question, Fin.sum_univ_four]
  rcases hs with rfl|rfl <;> fin_cases j <;> simp [walsh]
  · convert pair 0 1 using 2
    module
  · convert pair 0 2 using 2
    module
  · convert pair 0 3 using 2
    module
  · convert pair 2 3 using 2
    module
  · convert pair 1 3 using 2
    module
  · convert pair 1 2 using 2
    module

/-- A kernel vector copied into four columns lets us reuse the same
normalisation and letter estimates as for an input preparation. -/
theorem kernel_qutrit (P : M 3 3) (hd : P.det = 0) :
    ∃ Z : M 3 4, Qutrit Z ∧ P * colOuter Z Z 0 = 0 := by
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let a := 4 * ∑ j, Complex.normSq (v j)
  have ha : a ≠ 0 := by
    intro hz
    apply hv
    have he : ∑ j, Complex.normSq (v j) = 0 := by unfold a at hz; linarith
    funext i
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (v j))).mp
        he i (Finset.mem_univ _))
  let Z : M 3 4 := of fun j _ => normalise v a j
  have norm : (∑ j, Complex.normSq (normalise v a j)) = 1/4 :=
    (normalise_spec v a (by unfold a; ring)).1
  refine ⟨Z, ?_, ?_⟩
  · intro i
    simpa [Z] using norm
  · ext i k : 2
    have hi := congrFun hker i
    change ∑ j, P i j * v j = 0 at hi
    simp only [Matrix.mul_apply, colOuter, of_apply, Z, normalise, ite_eq_right ha,
      Matrix.zero_apply]
    calc
      _ = (∑ j, P i j * v j) * ((Real.sqrt a : ℂ)⁻¹ *
          star ((Real.sqrt a : ℂ)⁻¹ * v k)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hi,zero_mul]

theorem full_eval {H : M 3 3} (hf : Full H) {Z : M 3 4} (hz : Qutrit Z) :
    |evalBlock H (colOuter Z Z 0)| ≤ 1/4 := by
  obtain ⟨herm,h2,ht⟩ := hf
  obtain ⟨g,hg,hg2⟩ : ∃ g : ℝ, H.trace = -(g : ℂ) ∧ (g:ℂ)^2 = 1 := by
    rcases ht with t|t
    · exact ⟨-1, by norm_num [t], by norm_num⟩
    · exact ⟨1, by norm_num [t], by norm_num⟩
  let R : Readout := {
    F := fun _ => H
    K := fun _ => 0
    g := fun _ => g
    herm := fun _ => herm
    balance := fun _ => by simp [reflectionBlock,trace_fromBlocks,trace_smul,hg]
    refl := fun _ => by
      rw [reflectionBlock,fromBlocks_multiply]
      have bot : ((g:ℂ) • (1 : M 1 1))*((g:ℂ) • (1 : M 1 1)) = 1 := by
        rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← pow_two, hg2,one_smul]
      simp only [h2,bot,conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromBlocks_one]
  }
  exact qutrit_eval hz R 0 0

def residual (H N : M 3 3) := N - (3/10 : ℂ) • center H

theorem hs_sq (A B : M 3 3) : (hs A B)^2 ≤ sqF A * sqF B := by
  have h := hs_sum_sq_le (fun _ => A) (fun _ => B)
  norm_num at h
  linarith only [h]

private theorem small_trace {T H : M 3 3} {Z : M 3 4} (hz : Qutrit Z)
    (hf : Full H) (s : ℝ) (hsign : s = 1 ∨ s = -1)
    (ht : T.trace = 0)
    (hit : (T + ((3/10:ℂ)*s) • H + (13/30 : ℂ) • (1 : M 3 3)) * colOuter Z Z 0 = 0) :
    3/2 * (2/15:ℝ)^2 ≤ sqF T := by
  let W := colOuter Z Z 0
  have htW : W.trace = 1/4 := qutrit_trace hz _
  have he : Wᴴ = W := by
    ext i j : 2
    simp [W, colOuter, mul_comm]
  have hh : hs (center W) T = evalBlock T W := by
    unfold hs center evalBlock
    rw [conjTranspose_sub, he, conjTranspose_smul, conjTranspose_one, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, ht, smul_zero, sub_zero,
      trace_mul_comm]
  have eq := congrArg Matrix.trace hit
  change ((T + ((3/10:ℂ)*s) • H + (13/30 : ℂ) • (1 : M 3 3)) * W).trace = _ at eq
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
     trace_add, trace_add, trace_smul, trace_smul, htW, trace_zero, smul_eq_mul, smul_eq_mul] at eq
  have ev := abs_le.mp (full_eval hf hz)
  change -(1/4) ≤ (H*W).trace.re ∧ (H*W).trace.re ≤ 1/4 at ev
  have ub : hs (center W) T ≤ -(1/30) := by
    rw [hh, evalBlock]
    have realEq := congrArg Complex.re eq
    rcases hsign with rfl|rfl <;> norm_num [Complex.mul_re, Complex.mul_im] at realEq <;>
      linarith only [ev,realEq]
  have nw : sqF (center W) = 1/24 := by
    have z := hz 0
    simp at z
    rw [colOuter_center_sqF, z]
    norm_num
  have cs := hs_sq (center W) T
  rw [nw] at cs
  nlinarith only [cs, ub, sq_nonneg (hs (center W) T + 1/30)]

theorem kernel_residual {V : M 3 4} (hv : Qutrit V) (j : Fin 3)
    {H : M 3 3} (hf : Full H) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    3/2 * (2/15:ℝ)^2 ≤ sqF (center (V*Vᴴ) + (s:ℂ) • residual H (question V j)) := by
  obtain ⟨s,hsg,ht⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ H.trace = -(s : ℂ) := by
    rcases hf.2.2 with a|a
    · exact ⟨-1, Or.inr rfl, by simpa⟩
    · exact ⟨1, Or.inl rfl, by simpa⟩
  refine ⟨s,hsg,?_⟩
  obtain ⟨Z,hz,hit⟩ := kernel_qutrit _ (pair_singular V j s hsg)
  have hV : (V * Vᴴ).trace = 1 := by
    rw [tr_retained hv]
    simp [cost_sum]
  apply small_trace hz hf s hsg
  · simp only [residual,center,trace_add,trace_smul,trace_sub,trace_one,Fintype.card_fin,
      hV,question_trace hv,smul_eq_mul]
    norm_num
  · convert hit using 2
    unfold residual center
    rw [hV, ht]
    rcases hsg with rfl|rfl <;> norm_num <;> module

theorem sqF_add_real (A B : M 3 3) (c : ℝ) :
    sqF (A + (c:ℂ) • B) = sqF A + 2*c*hs A B + c^2*sqF B := by
  have flip : (Bᴴ*A).trace.re = (Aᴴ*B).trace.re := by
    rw [← Complex.conj_re (Aᴴ * B).trace, ← Complex.star_def,
      ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [sqF, hs, conjTranspose_add, conjTranspose_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, flip]
  ring

/-- A weighted two-term estimate for each of the two full reflections.
Adding them gives the same constant as the two-row Gram estimate. -/
theorem vertex_residual {V : M 3 4} (hv : Qutrit V) (j : Fin 3)
    {H : M 3 3} {k : ℕ} (h : Vertex H k) :
    (1-(k:ℝ))*(2/15)^2 ≤ (1-(k:ℝ))*sqF (center (V*Vᴴ)) +
      2*sqF (residual H (question V j)) := by
  rcases h with ⟨rfl,hf⟩|⟨rfl,_⟩
  · obtain ⟨s,hsign,low⟩ := kernel_residual hv j hf
    have nn := sqF_nonneg (center (V*Vᴴ) +
      ((-2*s : ℝ):ℂ) • residual H (question V j))
    rw [sqF_add_real] at nn low
    rw [Nat.cast_zero]
    rcases hsign with rfl|rfl <;> linarith only [low,nn]
  · rw [Nat.cast_one, sub_self,zero_mul,zero_mul,zero_add]
    exact mul_nonneg (by norm_num) (sqF_nonneg _)
end
end Birrell
