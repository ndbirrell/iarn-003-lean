module

public import Birrell.AttBase
public import Birrell.ExCompress

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Att
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d n : ℕ}

theorem letters_mul (T : M d n) (X : M n 4) (i : Fin 4) :
    letters (T*X) i = T * letters X i * Tᴴ := by
  have r : ray (T*X) i = T * ray X i := by
    ext a b : 2
    rfl
  rw [letters, letters, ray_outer, ray_outer, r, conjTranspose_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

theorem prior (A : M d 4) : withPrior (letters A) = pureLetters A := by
  funext i
  norm_num [withPrior,letters,smul_smul]

/-- Complete the transported POVM at a permissible label. The defect is invisible
on the column space, including when the compressed ambient dimension exceeds its rank. -/
theorem transport {T : M d n} {X : M n 4} (ht : ‖T‖ ≤ 1) (hx : Tᴴ*(T*X)=X)
    {O : Fin 3 → M d d} {D : Fin 4 → M d d} {k : Count}
    (ho : ∀ j, BinaryObservable (O j)) (hd : valid k D) :
    ∃ (F : Fin 3 → M n n) (G : Fin 4 → M n n),
      (∀ j, BinaryObservable (F j)) ∧ valid k G ∧
      success O (letters (T*X)) = success F (letters X) ∧
      matchLoss (letters (T*X)) D = matchLoss (letters X) G := by
  let B : M n n := 1-Tᴴ*T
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
        show (h.eigenvectorUnitary : M n n)ᴴ*(h.eigenvectorUnitary : M n n) = 1 from
          h.eigenvectorUnitary.property.1] at v
      rw [← Complex.ofReal_re (h.eigenvalues i),← Matrix.diagonal_apply_eq
        (fun j => (h.eigenvalues j : ℂ)) i,← v]
      simp only [Matrix.sub_apply,Matrix.one_apply_eq,Complex.sub_re,Complex.one_re]
      linarith
    rw [spectral_rep h,spectralMat]
    exact (posSemidef_diagonal_iff.mpr (fun i => Complex.zero_le_real.mpr (eig i))).mul_mul_conjTranspose_same _
  have bx : B*X=0 := by rw [show B = 1-Tᴴ*T from rfl,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_assoc,hx,sub_self]
  obtain ⟨m,hm⟩ : ∃ m, k = .three → D m = 0 := by
    by_cases h : k = .three
    · obtain ⟨m,hm⟩ := hd.2.2 h
      exact ⟨m, fun _ => hm⟩
    exact ⟨0, fun z => (h z).elim⟩
  obtain ⟨a,ha⟩ := exists_ne m
  let G := fun i => Tᴴ*D i*T + if i=a then B else 0
  refine ⟨fun j => Tᴴ*O j*T,G,fun j => (ho j).compress ht,⟨fun i => ?_,?_,?_⟩,?_,?_⟩
  · apply ((hd.1 i).conjTranspose_mul_mul_same T).add
    split
    · exact bp
    · exact PosSemidef.zero
  · simp only [G,Finset.sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,hd.2.1,
      Matrix.mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true,B]
    abel
  · intro h
    exact ⟨m, by simp [G,hm h,Ne.symm ha]⟩
  · have w (j) : walsh (withPrior (letters (T*X))) j =
        T * walsh (withPrior (letters X)) j * Tᴴ := by
      have u (i) : withPrior (letters (T*X)) i = T * withPrior (letters X) i * Tᴴ := by
        rw [withPrior,letters_mul,withPrior,Matrix.mul_smul,Matrix.smul_mul]
      fin_cases j <;> simp [walsh,u,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul]
    simp only [success,response,w,compression_pairing]
  · apply Finset.sum_congr rfl
    intro i _
    have kill : B*letters X i=0 := by
      rw [letters,Matrix.mul_smul,ray_outer,← Matrix.mul_assoc,show B*ray X i=0 by
        ext a b : 2
        exact congrArg (fun H : M n 4 => H a i) bx,Matrix.zero_mul,smul_zero]
    have z : (if i=a then B else (0:M n n))*letters X i=0 := by
      split
      · exact kill
      · exact Matrix.zero_mul _
    rw [letters_mul,compression_pairing,show G i = Tᴴ*D i*T + if i=a then B else 0 from rfl,Matrix.add_mul,z,add_zero]

end
end Birrell.Decode.Att
