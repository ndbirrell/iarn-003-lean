module

public import Birrell.ClassSignRange

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

variable {A O : Matrix ι ι ℂ}

variable {W : Matrix ι (Fin 4) ℂ} {e : ℝ} {V : unitary (M 4 4)} {j : Fin 3}

theorem zero_readout (W : Matrix ι (Fin 4) ℂ) (j : Fin 3)
    (z : traceNorm (walsh (pureLetters W) j) = 0) :
    walsh (pureLetters W) j = 0 ∧
    ∀ O : Matrix ι ι ℂ, (O * walsh (pureLetters W) j).trace.re = 0 := by
  have h := signed_hermitian W j
  rw [spectral_rep h,spectral_traceNorm] at z
  have d (i) : h.eigenvalues i = 0 :=
    abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg _)).mp
      z i (Finset.mem_univ _))
  have m : walsh (pureLetters W) j = 0 := by
    rw [spectral_rep h,spectralMat]
    simp [d]
  exact ⟨m,fun O => by simp [m]⟩

/-- An inverse on the occupied subspace. The inverse vanishes on the
orthogonal complement by the choice of reciprocal at zero. -/
theorem signed_inverse (hw : WeightedFour W) (hg : Wᴴ*W=spectralMat V (spec e 0 0))
    (lo : 0 ≤ e) (hi : e < 1/2) (pos : 0 < traceNorm (walsh (pureLetters W) j)) :
    let Z := walsh (pureLetters W) j
    ∃ B : Matrix ι ι ℂ, B.IsHermitian ∧ B*Z*W=W ∧ Z*B*W=W := by
  intro Z
  have h : Z.IsHermitian := signed_hermitian W j
  let B := spectralMat h.eigenvectorUnitary fun i => (h.eigenvalues i)⁻¹
  have c : B*Z=Z*B := by
    conv_lhs => rhs; rw [spectral_rep h]
    conv_rhs => lhs; rw [spectral_rep h]
    unfold B
    rw [spectral_mul,spectral_mul]
    simp only [mul_comm]
  have r : B*Z*Z=1*Z := by
    rw [Matrix.one_mul]
    change spectralMat h.eigenvectorUnitary (fun i => (h.eigenvalues i)⁻¹)*Z*Z=Z
    conv_lhs => lhs; rhs; rw [spectral_rep h]
    conv_lhs => rhs; rw [spectral_rep h]
    conv_rhs => rw [spectral_rep h]
    rw [spectral_mul,spectral_mul]
    congr 1
    funext i
    by_cases z : h.eigenvalues i = 0
    · simp [z]
    · field_simp
  have t := range_cancel hw hg lo hi pos (B*Z) 1 r
  rw [Matrix.one_mul] at t
  exact ⟨B,spectral_herm _ _,t,by rw [← c,t]⟩

/-- Spectral sign, with value +1 on the kernel. -/
def signReflection (A : Mat) (h : A.IsHermitian) : Mat :=
  spectralMat h.eigenvectorUnitary (fun i => if 0 ≤ h.eigenvalues i then 1 else -1)

theorem sign_reflection (h : A.IsHermitian) :
    let S := signReflection A h
    S.IsHermitian ∧ S*S=1 ∧ S*A=CFC.abs A := by
  let d := h.eigenvalues
  let s := fun i => if 0 ≤ d i then (1:ℝ) else -1
  have a (i) : s i = 1 ∨ s i = -1 := by unfold s; split <;> simp
  have b (i) : s i * d i = |d i| := by
    unfold s
    split
    · rename_i p; rw [abs_of_nonneg p,one_mul]
    · rename_i p; rw [abs_of_neg (lt_of_not_ge p),neg_one_mul]
  refine ⟨spectral_herm _ _,spectral_refl _ a,?_⟩
  exact (congrArg (fun X : Mat => signReflection A h * X) (spectral_rep h)).trans
    ((sign_product _ b).trans (congrArg CFC.abs (spectral_rep h).symm))

omit [DecidableEq ι] in
private theorem occupied_mul {F G : Matrix ι ι ℂ} (t : F*W=G*W) (j : Fin 3) :
    F*walsh (pureLetters W) j = G*walsh (pureLetters W) j := by
  rw [signed_gram]
  simp only [← Matrix.mul_assoc,t]

/-- Exact classification at nonzero bias magnitude. The sign convention
on the kernel does not restrict the measurement outside the occupied span. -/
theorem signed_readout (hw : WeightedFour W) (hg : Wᴴ*W=spectralMat V (spec e 0 0))
    (lo : 0 ≤ e) (hi : e < 1/2) (pos : 0 < traceNorm (walsh (pureLetters W) j))
    (ho : BinaryObservable O) :
    let Z := walsh (pureLetters W) j
    let S := signReflection Z (signed_hermitian W j)
    ((O*Z).trace.re = traceNorm Z ↔ O*W = S*W) ∧
    ((O*Z).trace.re = -traceNorm Z ↔ O*W = -(S*W)) ∧
    (|(O*Z).trace.re| = traceNorm Z ↔ O*W = S*W ∨ O*W = -(S*W)) := by
  intro Z S
  have h : Z.IsHermitian := signed_hermitian W j
  have s : S*Z = CFC.abs Z := (sign_reflection h).2.2
  have cancel : ∀ F G : Mat, F*Z=G*Z ↔ F*W=G*W :=
    fun F G => ⟨range_cancel hw hg lo hi pos _ _,fun t => occupied_mul t j⟩
  have p := sign_optimal h ho
  have n := sign_optimal h (show BinaryObservable (-O) from
    ⟨ho.1.neg,by rw [norm_neg]; exact ho.2⟩)
  rw [← s,cancel] at p n
  rw [neg_mul,trace_neg,Complex.neg_re,neg_eq_iff_eq_neg,Matrix.neg_mul,neg_eq_iff_eq_neg] at n
  refine ⟨p,n,?_⟩
  rw [← p,← n]
  exact abs_eq ((Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp
    (CFC.abs_nonneg Z)).trace_nonneg).1)

end
end Birrell.Decode.Classify
