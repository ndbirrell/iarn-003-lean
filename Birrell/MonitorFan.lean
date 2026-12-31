module

public import Birrell.MonitorBase

/-! The auxiliary upper bound in the exact monitor reduction. The pass effect
is diagonalised in descending order. The rank bound applies with repeated
top eigenvectors, zero identification effects and invalid outcomes. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Monitor
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {d : ℕ} {α : Type} [Fintype α]

/-- A projector containing all supplied columns. -/
theorem column_span_projection (B : Matrix (Fin d) α ℂ) :
    ∃ P : M d d, IsStarProjection P ∧ P.rank ≤ Fintype.card α ∧ P * B = B := by
  classical
  have h := isHermitian_mul_conjTranspose_self B
  let s := Finset.univ.filter fun i => h.eigenvalues i ≠ 0
  have small : s.card ≤ Fintype.card α := by
    unfold s
    rw [← Fintype.card_subtype, ← h.rank_eq_card_non_zero_eigs]
    exact (rank_mul_le_left _ _).trans (rank_le_card_width B)
  let f : Fin d → ℝ := fun i => if i ∈ s then 1 else 0
  let V := h.eigenvectorUnitary
  let P := spectralMat V f
  have idem : P * P = P := by
    unfold P
    rw [spectral_mul]
    apply congrArg (spectralMat V)
    funext i
    by_cases e : i ∈ s <;> simp [f,e]
  have hp : IsStarProjection P := ⟨idem,spectral_herm V f⟩
  have tr : (P.rank : ℝ) = s.card := by
    rw [← projection_rank_trace hp]
    unfold P
    rw [spectral_trace,Complex.ofReal_re]
    simp [f]
  have keep : P * (B * Bᴴ) = B * Bᴴ := by
    rw [spectral_rep h, show P = spectralMat V f from rfl, spectral_mul]
    apply congrArg (spectralMat V)
    funext i
    by_cases e : h.eigenvalues i = 0 <;> simp [f,s,e]
  have hz : (P * B - B) * Bᴴ = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, keep, sub_self]
  refine ⟨P,hp,(show P.rank = s.card by exact_mod_cast tr).le.trans small, ?_⟩
  apply sub_eq_zero.mp
  apply trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [conjTranspose_sub, conjTranspose_mul, Matrix.mul_sub, ← Matrix.mul_assoc, hz,
    Matrix.zero_mul, sub_zero, trace_zero]

private def rotatedDiag (V : unitary (M d d)) (X : M d d) (i : Fin d) : ℝ :=
  (((V : M d d)ᴴ * X * (V : M d d)) i i).re

private theorem rot_sum (V : unitary (M d d)) (X : M d d) :
    ∑ i, rotatedDiag V X i = X.trace.re := by
  have e : ((V : M d d)ᴴ * X * (V : M d d)).trace = X.trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc,
      show (V : M d d) * (V : M d d)ᴴ = 1 from V.property.2,Matrix.one_mul]
  simpa [rotatedDiag,Matrix.trace,Complex.re_sum] using congrArg Complex.re e

private theorem rot_pos (V : unitary (M d d)) {X : M d d} (hX : X.PosSemidef) (i) :
    0 ≤ rotatedDiag V X i :=
  (Complex.nonneg_iff.mp (hX.conjTranspose_mul_mul_same (V : M d d)).diag_nonneg).1

private theorem p_psd {P : M d d} (hp : IsStarProjection P) : P.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self P
  rwa [show Pᴴ = P from hp.isSelfAdjoint,show P*P = P from hp.isIdempotentElem] at h

/-- The span of any one choice of top directions controls the sum of
scores. No pure-state hypothesis on the auxiliary encoding is used. -/
theorem auxiliary_top_span (hd : 0 < d) (F σ : α → M d d)
    (hf : ∀ j, (F j).PosSemidef) (hs : ∀ j, Density (σ j)) :
    ∃ P : M d d, IsStarProjection P ∧ P.rank ≤ Fintype.card α ∧
      ∑ j, (F j * σ j).trace.re ≤ (P * ∑ j, F j).trace.re := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let f := fun j => (hf j).isHermitian.eigenvalues
  let U := fun j => (hf j).isHermitian.eigenvectorUnitary
  choose a _ ha using fun j => Finset.exists_max_image Finset.univ (f j) Finset.univ_nonempty
  let B : Matrix (Fin d) α ℂ := Matrix.of fun i j => (U j : M d d) i (a j)
  obtain ⟨P,hP,hr,hB⟩ := column_span_projection B
  refine ⟨P,hP,hr,?_⟩
  rw [Matrix.mul_sum,trace_sum,Complex.re_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have eq : F j = spectralMat (U j) (f j) := spectral_rep (hf j).isHermitian
  have tr := rot_sum (U j) (σ j)
  rw [(hs j).2,Complex.one_re] at tr
  have upper := Finset.sum_le_sum (s := Finset.univ) fun i hi =>
    mul_le_mul_of_nonneg_left (ha j i hi) (rot_pos (U j) (hs j).1 i)
  rw [← Finset.sum_mul,tr,one_mul] at upper
  have one : rotatedDiag (U j) P (a j) = 1 := by
    let W : M d d := U j
    have col (i) : (P * W) i (a j) = W i (a j) := by
      simpa [B,W,Matrix.mul_apply] using congrArg (fun H => H i j) hB
    have h : (Wᴴ * P * W) (a j) (a j) = (Wᴴ * W) (a j) (a j) := by
      rw [Matrix.mul_assoc,Matrix.mul_apply]
      conv_rhs => rw [Matrix.mul_apply]
      simp only [col]
    rw [show Wᴴ * W = 1 from (U j).property.1, Matrix.one_apply_eq] at h
    exact congrArg Complex.re h
  have low := Finset.single_le_sum
    (f := fun i => rotatedDiag (U j) P i * f j i)
    (fun i _ => mul_nonneg (rot_pos (U j) (p_psd hP) i) ((hf j).eigenvalues_nonneg i))
    (Finset.mem_univ (a j))
  rw [one,one_mul] at low
  rw [trace_mul_comm (F j),eq,spectral_pairing,spectral_pairing]
  exact upper.trans low

/-- Variational bound at a spectral cut. Only a bound on the projector
rank is required. The residual eigenvalues are in increasing order. -/
theorem residual_ky_fan {V : unitary (M d d)} {s : Fin d → ℝ}
    (ho : Antitone s) (hb : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)
    (k : Fin d) {P : M d d} (hp : IsStarProjection P)
    (hr : (P.rank : ℝ) ≤ ∑ i : Fin d, if k ≤ i then (1:ℝ) else 0) :
    (P * (1 - spectralMat V s)).trace.re ≤
      ∑ i : Fin d, if k ≤ i then 1 - s i else 0 := by
  let w := rotatedDiag V P
  have top (i) : w i ≤ 1 := by
    have hi := rot_pos V (p_psd hp.one_sub) i
    unfold rotatedDiag at hi
    rw [Matrix.mul_sub, Matrix.mul_one,Matrix.sub_mul,
      show (V : M d d)ᴴ * V = 1 from V.property.1,
      Matrix.sub_apply,Matrix.one_apply_eq,Complex.sub_re,Complex.one_re] at hi
    exact sub_nonneg.mp hi
  let c := 1 - s k
  have hc : 0 ≤ c := sub_nonneg.mpr (hb k).2
  have point (i : Fin d) :
      w i - w i * s i ≤ w i * c + ((if k ≤ i then 1 - s i else 0) -
        (if k ≤ i then (1:ℝ) else 0) * c) := by
    unfold c
    by_cases h : k ≤ i
    · rw [ite_eq_left h,ite_eq_left h]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (top i)) (sub_nonneg.mpr (ho h))]
    · rw [ite_eq_right h,ite_eq_right h]
      nlinarith only [mul_nonneg (rot_pos V (p_psd hp) i)
        (sub_nonneg.mpr (ho (le_of_not_ge h)))]
  have bound := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul] at bound
  have tr : ∑ i, w i = P.trace.re := rot_sum V P
  rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re,spectral_pairing]
  change P.trace.re - ∑ i, w i * s i ≤ _
  rw [tr] at bound
  rw [← projection_rank_trace hp] at hr
  linarith only [bound,mul_le_mul_of_nonneg_right hr hc]

variable {D : ℕ}

private theorem sum_tail_slots (hd : D < d) (a : Fin D) (f : Fin d → ℝ) :
    (∑ j : Fin D, if a ≤ j then f (slot hd j) else 0) =
      ∑ i : Fin d, if slot hd a ≤ i then f i else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => slot hd j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    have h := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by unfold slot; simp only [Fin.mk_le_mk]; omega⟩
  · intro j _ l _ he
    have e : d-D+j.val = d-D+l.val := congrArg Fin.val he
    exact Fin.ext (Nat.add_left_cancel e)
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    change d-D+a.val ≤ i.val at h
    refine ⟨⟨i.val-(d-D),by omega⟩,?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change a.val ≤ i.val-(d-D); omega⟩
    · unfold slot
      ext; simp; omega

/-- Fan bound for a tail of auxiliary labels. Includes invalid effects. -/
theorem fan_tail (hd : D < d) {S : M d d} {F σ : Fin D → M d d}
    (h : Detector S F σ) {V : unitary (M d d)} {s : Fin d → ℝ}
    (he : S = spectralMat V s) (ho : Antitone s) (hb : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)
    (a : Fin D) :
    (∑ j : Fin D, if a ≤ j then (F j * σ j).trace.re else 0) ≤
    ∑ j : Fin D, if a ≤ j then 1 - s (slot hd j) else 0 := by
  let J := Finset.univ.filter fun j => a ≤ j
  obtain ⟨P,hp,hr,hbound⟩ := auxiliary_top_span (show 0 < d by omega)
    (fun j : J => F j) (fun j : J => σ j) (fun j => h.2.1 j) (fun j => h.2.2.2 j)
  have rank : (P.rank : ℝ) ≤ ∑ i : Fin d, if slot hd a ≤ i then (1:ℝ) else 0 := by
    rw [← sum_tail_slots hd a (fun _ => 1),← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul,mul_one]
    rw [Fintype.card_coe] at hr
    exact_mod_cast hr
  have subset : (P * ∑ j : J, F j).trace.re ≤ (P * ∑ j, F j).trace.re := by
    rw [Finset.sum_coe_sort J F,Matrix.mul_sum,Matrix.mul_sum,trace_sum,
      trace_sum,Complex.re_sum,Complex.re_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      (fun j _ _ => pairing_nonneg (p_psd hp) (h.2.1 j))
  have resid := pairing_nonneg (p_psd hp) h.2.2.1
  rw [Matrix.mul_sub,trace_sub,Complex.sub_re] at resid
  rw [← Finset.sum_filter,← Finset.sum_coe_sort J (fun j => (F j * σ j).trace.re),
    sum_tail_slots hd a (fun i => 1 - s i)]
  refine hbound.trans (subset.trans ((sub_nonneg.mp resid).trans ?_))
  rw [he]
  exact residual_ky_fan ho hb _ hp rank

end
end Birrell.Monitor

