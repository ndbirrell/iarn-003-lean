module

public import Birrell.ExBase

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- Complete the compressed measurement at a label other than the omitted one.
The added effect vanishes on all four prepared columns. -/
theorem compress_omitted {T : Matrix ι (Fin 4) ℂ} {X : M 4 4}
    (ht : ‖T‖ ≤ 1) (hx : Tᴴ*(T*X) = X)
    {D : Fin 4 → Mat} (hd : NullExclusion D) {m : Fin 4} (hm : D m=0) :
    ∃ F : Fin 4 → M 4 4, NullExclusion F ∧ F m=0 ∧
      matchLoss (letters4 X) F =
      matchLoss (fun i => (4:ℂ) • pureLetters (T*X) i) D := by
  let B : M 4 4 := 1-Tᴴ*T
  have bp : B.PosSemidef := by
    have norm : ‖Tᴴ*T‖ ≤ 1 := by
      apply (Matrix.l2_opNorm_mul _ _).trans
      rw [Matrix.l2_opNorm_conjTranspose]
      nlinarith [norm_nonneg T]
    have o : BinaryObservable (Tᴴ*T) := ⟨(posSemidef_conjTranspose_mul_self T).isHermitian,norm⟩
    have h : B.IsHermitian := isHermitian_one.sub o.1
    have eig (i) : 0 ≤ h.eigenvalues i := by
      have d := (le_abs_self _).trans (o.bounded h.eigenvectorUnitary i)
      have v := spectral_diag h
      unfold B at v
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
        show (h.eigenvectorUnitary : M 4 4)ᴴ*(h.eigenvectorUnitary : M 4 4) = 1 from
          h.eigenvectorUnitary.property.1] at v
      rw [← Complex.ofReal_re (h.eigenvalues i),← Matrix.diagonal_apply_eq
        (fun j => (h.eigenvalues j : ℂ)) i,← v]
      simp only [Matrix.sub_apply,Matrix.one_apply_eq,Complex.sub_re,Complex.one_re]
      linarith
    rw [spectral_rep h,spectralMat]
    exact (posSemidef_diagonal_iff.mpr (fun i => Complex.zero_le_real.mpr (eig i))).mul_mul_conjTranspose_same _
  have bx : B*X=0 := by rw [show B = 1-Tᴴ*T from rfl,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_assoc,hx,sub_self]
  obtain ⟨k,hk⟩ := exists_ne m
  let F := fun i => Tᴴ*D i*T + if i=k then B else 0
  have zf : F m=0 := by simp [F,hm,Ne.symm hk]
  refine ⟨F,⟨fun i => ?_,?_,m,zf⟩,zf,?_⟩
  · apply ((hd.1 i).conjTranspose_mul_mul_same T).add
    split
    · exact bp
    · exact PosSemidef.zero
  · simp only [F,Finset.sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,hd.2.1,
      Matrix.mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true,B]
    abel
  · apply Finset.sum_congr rfl
    intro i _
    have kill : B*colOuter X X i=0 := by
      change B*pureLetters X i=0
      rw [ray_outer,← Matrix.mul_assoc,show B*ray X i=0 by
        ext a b : 2
        exact congrArg (fun H : M 4 4 => H a i) bx,Matrix.zero_mul]
    have z : (if i=k then B else (0:M 4 4))*colOuter X X i=0 := by
      split
      · exact kill
      · exact Matrix.zero_mul _
    simp only [letters4,F,cmp_column,Matrix.mul_smul,trace_smul,Matrix.add_mul,z,
      add_zero,compression_pairing]

theorem compress_three {T : Matrix ι (Fin 4) ℂ} {X : M 4 4}
    (ht : ‖T‖ ≤ 1) (hx : Tᴴ*(T*X) = X)
    {D : Fin 4 → Mat} (hd : NullExclusion D) :
    ∃ F : Fin 4 → M 4 4, NullExclusion F ∧
      matchLoss (letters4 X) F =
      matchLoss (fun i => (4:ℂ) • pureLetters (T*X) i) D := by
  obtain ⟨_,hm⟩ := hd.2.2
  obtain ⟨F,hf,_,hl⟩ := compress_omitted ht hx hd hm
  exact ⟨F,hf,hl⟩

theorem J_proj : IsStarProjection J := by
  constructor
  · change J*J=J
    rw [J,diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp
  · change Jᴴ=J
    simp [J]
    intro i
    fin_cases i <;> simp

theorem J_rank : J.rank=2 := by
  have h := projection_rank_trace J_proj
  have t : J.trace=2 := by norm_num [J,Matrix.trace,Fin.sum_univ_succ]
  rw [t] at h
  have r : (J.rank:ℝ)=2 := by simpa using h.symm
  exact_mod_cast r

theorem J_cost (V : unitary (M 4 4)) {q a b : ℝ} (ho : Ordered q a b) :
    projectorCost J (frame V (spec q a b) * (frame V (spec q a b))ᴴ) = q := by
  rw [frame_mean V ho.nn,projectorCost,trace_mul_comm,trJ]
  simp [spec];ring

end
end Birrell.Decode
