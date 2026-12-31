module

public import Birrell.ClassSignTransfer

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

variable {A O : Matrix ι ι ℂ}

private theorem spectral_rank (V : unitary Mat) (d : ι → ℝ) :
    (spectralMat V d).rank = (Finset.univ.filter fun i => d i ≠ 0).card := by
  let D : Mat := Matrix.diagonal (fun i => (d i:ℂ))
  have hv : (V:Mat)ᴴ * (V:Mat)=1 := V.property.1
  have h : (V:Mat)ᴴ * spectralMat V d * V = D := by
    rw [spectralMat,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul,
      Matrix.mul_assoc,hv,Matrix.mul_one]
  have r : D.rank = (Finset.univ.filter fun i => d i ≠ 0).card := by
    simp [D,rank_diagonal,Fintype.card_subtype]
  rw [← r]
  refine le_antisymm ?_ ?_
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · rw [← h]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private theorem rank_two_min (ha : A.IsHermitian) (ht : A.trace = 0)
    (hn : 0 < traceNorm A) : 2 ≤ A.rank := by
  rw [spectral_rep ha,spectral_trace] at ht
  rw [spectral_rep ha,spectral_traceNorm] at hn
  rw [spectral_rep ha,spectral_rank]
  by_contra! lt
  let d := ha.eigenvalues
  have t : ∑ i, d i = 0 := by exact_mod_cast ht
  have card : (Finset.univ.filter fun i => d i ≠ 0).card ≤ 1 := Nat.le_of_lt_succ lt
  have z (i) : d i = 0 := by
    by_contra ne
    have e : ∑ j,d j = d i := by
      apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      intro j _ n
      by_contra nj
      exact n ((Finset.card_le_one_iff.mp card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nj⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))
    exact ne (e.symm.trans t)
  change 0 < ∑ i,|d i| at hn
  simp [z] at hn

variable {W : Matrix ι (Fin 4) ℂ} {e : ℝ} {V : unitary (M 4 4)} {j : Fin 3}

omit [DecidableEq ι] in
theorem signed_trace (hw : WeightedFour W) (j : Fin 3) :
    (walsh (pureLetters W) j).trace = 0 := by
  fin_cases j <;> simp [walsh,weighted_trace hw]

omit [DecidableEq ι] in
private theorem question_full (W : Matrix ι (Fin 4) ℂ) (j : Fin 3) (h : W.rank=4) :
    4 ≤ (walsh (pureLetters W) j).rank := by
  let D : M 4 4 := Matrix.diagonal (fun i => (signD j i:ℂ))
  have d : D*D=1 := by
    rw [show D=Matrix.diagonal (fun i => (signD j i:ℂ)) from rfl,diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext i
    fin_cases j <;> fin_cases i <;> norm_num [signD]
  have r : 4 ≤ (W*D).rank := by
    have k := rank_mul_le_left (W*D) D
    rwa [Matrix.mul_assoc,d,Matrix.mul_one,h] at k
  have t := rank_mul_ge (W*D) Wᴴ
  rw [rank_conjTranspose,h,Fintype.card_fin] at t
  rw [signed_gram]
  change 4 ≤ (W*D*Wᴴ).rank
  omega

/-- The signed operator and the preparation matrix have equal ranges.
The $e=0$ case only uses the traceless, Hermitian, nonzero restriction
to a two-dimensional occupied span. -/
theorem occupied_range (hw : WeightedFour W) (hg : Wᴴ*W=spectralMat V (spec e 0 0))
    (lo : 0 ≤ e) (hi : e < 1/2) (pos : 0 < traceNorm (walsh (pureLetters W) j)) :
    LinearMap.range (walsh (pureLetters W) j).mulVecLin = LinearMap.range W.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [signed_gram,Matrix.mul_assoc,mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  rw [finrank_range_mulVecLin,finrank_range_mulVecLin]
  have r : W.rank = (Finset.univ.filter fun i => spec e 0 0 i ≠ 0).card := by
    rw [← rank_conjTranspose_mul_self W,hg,spectral_rank]
  rcases lo.eq_or_lt with z | p
  · subst e
    have z : (Finset.univ.filter fun i => spec 0 0 0 i ≠ 0) = {0,1} := by
      ext i; fin_cases i <;> norm_num [spec]
    rw [r,z]
    simpa using rank_two_min (signed_hermitian W j) (signed_trace hw j) pos
  · have f : (Finset.univ.filter fun i => spec e 0 0 i ≠ 0) = Finset.univ := by
      ext i; fin_cases i <;> simp [spec] <;> linarith
    rw [f,Finset.card_univ,Fintype.card_fin] at r
    rw [r]
    exact question_full W j r

theorem range_cancel (hw : WeightedFour W) (hg : Wᴴ*W=spectralMat V (spec e 0 0))
    (lo : 0 ≤ e) (hi : e < 1/2) (pos : 0 < traceNorm (walsh (pureLetters W) j))
    (F G : Matrix ι ι ℂ) (eq : F * walsh (pureLetters W) j = G * walsh (pureLetters W) j) :
    F*W=G*W := by
  have a := congrArg Matrix.mulVecLin eq
  rw [mulVecLin_mul,mulVecLin_mul] at a
  apply Matrix.mulVecLin_injective
  rw [mulVecLin_mul,mulVecLin_mul]
  apply LinearMap.ext
  intro x
  have b : W.mulVecLin x ∈ LinearMap.range (walsh (pureLetters W) j).mulVecLin := by
    rw [occupied_range hw hg lo hi pos]
    exact ⟨x,rfl⟩
  obtain ⟨y,k⟩ := b
  simp only [LinearMap.comp_apply,← k]
  exact DFunLike.congr_fun a y

end
end Birrell.Decode.Classify
