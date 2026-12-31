module

public import Birrell.ExBase

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

def FrameWeights (A : M 4 4) (q : ℝ) (w : Fin 3 → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ ∀ j,
    (bias A j)^2 = 4*(1-q)*q + (1-2*q)^2*w j ∧
    ∀ i l, i ≠ l → signD j i = signD j l → overlap A i l = (1-2*q)^2*w j

theorem frame_pairs {A : M 4 4} {V : unitary (M 4 4)} {q : ℝ}
    (lo : 0 ≤ q) (hi : q ≤ 1/2) (ha : WeightedFour A)
    (he : Aᴴ*A = spectralMat V (spec q 0 0)) :
    gap A q = 0 ∧ ∀ j i l, i ≠ l → signD j i = signD j l →
      overlap A i l = (bias A j)^2 - 4*(1-q)*q := by
  have ho : Ordered q 0 0 := ⟨lo,hi,le_rfl,le_rfl,lo,by linarith⟩
  obtain ⟨_,z,r⟩ := gram_bound ha ho he
  refine ⟨z.mpr ⟨rfl,rfl⟩,fun j i l h s => ?_⟩
  have t := r j i l h s
  simp at t
  linarith

/-- Paper 1 Lemma 2, including the two pairs of each partition. -/
theorem lemma2 {q : ℝ} {A : M 4 4} {V : unitary (M 4 4)}
    (lo : 0 ≤ q) (hi : q < 1/2) (ha : WeightedFour A)
    (he : Aᴴ*A = spectralMat V (spec q 0 0)) :
    ∃ w, FrameWeights A q w := by
  obtain ⟨z,r⟩ := frame_pairs lo hi.le ha he
  have d : 0 < (1-2*q)^2 := by exact sq_pos_of_ne_zero (by linarith)
  let w := fun j => ((bias A j)^2 - 4*(1-q)*q)/(1-2*q)^2
  have eq (j) : (1-2*q)^2*w j = (bias A j)^2 - 4*(1-q)*q :=
    mul_div_cancel₀ _ d.ne'
  refine ⟨w,fun j => ?_,?_,fun j => ⟨by rw [eq]; ring, fun i l h s => (r j i l h s).trans (eq j).symm⟩⟩
  · unfold w
    rw [← r j 0 j.succ (by fin_cases j <;> decide) (by fin_cases j <;> rfl)]
    exact div_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) d.le
  · apply mul_left_cancel₀ d.ne'
    rw [Finset.mul_sum]
    simp only [eq,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold gap S at z
    push_cast
    linarith

theorem lemma2_converse {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1/2)
    (w : Fin 3 → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) :
    ∃ (A P : M 4 4) (V : unitary (M 4 4)), WeightedFour A ∧
      Aᴴ*A = spectralMat V (spec q 0 0) ∧ IsStarProjection P ∧ P.rank=2 ∧
      (∀ i, 1-(P * letters4 A i).trace.re=q) ∧ FrameWeights A q w := by
  let t := fun j => Real.sqrt (w j)
  have h (j) : (t j)^2 = w j := Real.sq_sqrt (hw j)
  obtain ⟨A,P,hn,hp,hr,hc,⟨V,he⟩,r⟩ := witness (x:=t 0) (y:=t 1) (z:=t 2) lo hi
    (by rw [h,h,h]; simpa [Fin.sum_univ_three] using hs)
  have ha := diag_weighted.mpr hn
  have f := (frame_pairs lo hi ha he).2
  refine ⟨A,P,V,ha,he,hp,hr,fun i => by rw [hc];ring,hw,hs,fun j => ?_⟩
  have g := r j
  rw [show ![t 0,t 1,t 2] j = t j by fin_cases j <;> rfl,h,
    f j 0 j.succ (by fin_cases j <;> decide) (by fin_cases j <;> rfl)] at g
  exact ⟨by linarith,fun i l h s => (f j i l h s).trans g⟩

end
end Birrell.Decode
