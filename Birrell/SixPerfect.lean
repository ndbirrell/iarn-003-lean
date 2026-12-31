module

public import Birrell.FiveRank

/-! Paper 2, Proposition 7. Perfect decoding and the cost of a rank-k pass. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}

/-- Dimension-independent form of the trace pairing argument for qutrits. -/
theorem pairing_zero {A B : M d d} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : (A*B).trace.re = 0) : A*B = 0 := by
  obtain ⟨D,hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  rw [star_eq_conjTranspose] at hd
  rw [hd,← Matrix.mul_assoc,trace_mul_comm, ← Matrix.mul_assoc] at h
  have htr : (D * A * Dᴴ).trace = 0 :=
    Complex.ext h (Complex.nonneg_iff.mp (ha.mul_mul_conjTranspose_same D).trace_nonneg).2.symm
  obtain ⟨C,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [star_eq_conjTranspose] at hc
  have hz : C * Dᴴ = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc D Cᴴ, ← hc, htr]
  rw [hc,hd,← Matrix.mul_assoc,Matrix.mul_assoc Cᴴ C,hz,Matrix.mul_zero,Matrix.zero_mul]

theorem perfect_orthogonal {ρ : Fin 4 → M d d} {E F : Fin 3 → M d d}
    (hρ : ∀ i, Density (ρ i)) (he : ∀ j, BinaryEffects (E j) (F j))
    (hs : paperSuccess ρ E F = 1) {i l : Fin 4} (hil : i ≠ l) :
    ρ i * ρ l = 0 := by
  let W := fun j k => 1 - correctEffect E F j k
  have pos (j k) : (W j k).PosSemidef := by
    have o : correctEffect E F j k = E j ∨ correctEffect E F j k = F j := by
      fin_cases j <;> fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl
    unfold W
    rw [← (he j).2.2]
    rcases o with r|r
    · rw [r,add_sub_cancel_left]; exact (he j).2.1
    · rw [r,add_sub_cancel_right]; exact (he j).1
  have z : ∑ j, ∑ k, (W j k * ρ k).trace.re = 0 := by
    simp only [W,Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,
      fun k => (hρ k).2,Complex.one_re,Finset.sum_sub_distrib]
    norm_num
    unfold paperSuccess at hs
    linarith
  have n (j k) := pairing_nonneg (pos j k) (hρ k).1
  have vanish (j k) : W j k * ρ k = 0 := by
    have e := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Finset.sum_nonneg fun k _ => n j k)).mp z j (Finset.mem_univ _)
    exact pairing_zero (pos j k) (hρ k).1
      ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => n j k)).mp e k (Finset.mem_univ _))
  have different : ∃ j, W j i + W j l = 1 := by
    have aux (j : Fin 3) : (1-E j)+(1-F j) = 1 := by
      rw [sub_add_sub_comm,(he j).2.2,add_sub_cancel_right]
    have rev (j : Fin 3) : (1-F j)+(1-E j) = 1 := (add_comm _ _).trans (aux j)
    fin_cases i <;> fin_cases l <;> first
      | exact (hil rfl).elim
      | exact ⟨0,aux 0⟩
      | exact ⟨1,aux 1⟩
      | exact ⟨0,rev 0⟩
      | exact ⟨1,rev 1⟩
  obtain ⟨j,hj⟩ := different
  have left : ρ i * W j i = 0 := by
    have t := congrArg Matrix.conjTranspose (vanish j i)
    simpa only [conjTranspose_mul,conjTranspose_zero,(hρ i).1.isHermitian.eq,
      (pos j i).isHermitian.eq] using t
  calc
    _ = ρ i * (W j i + W j l) * ρ l := by rw [hj,Matrix.mul_one]
    _ = 0 := by rw [Matrix.mul_add,left,zero_add,Matrix.mul_assoc,vanish,Matrix.mul_zero]

/-- A trace-one positive matrix is a contraction, so its square lies below it. -/
theorem density_slack {A : M d d} (ha : Density A) : (A-A*A).PosSemidef := by
  let V := ha.1.isHermitian.eigenvectorUnitary
  let s := ha.1.isHermitian.eigenvalues
  have nn : ∀ i, 0 ≤ s i := ha.1.eigenvalues_nonneg
  have rep : A = spectralMat V s := spectral_rep ha.1.isHermitian
  have tr := ha.2
  rw [rep,spectral_trace,Complex.ofReal_eq_one] at tr
  have u (i) : s i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)).trans_eq tr
  have h : A-A*A = spectralMat V (fun i => s i-s i*s i) := by
    rw [rep,spectral_mul]
    unfold spectralMat
    rw [← Matrix.sub_mul,← Matrix.mul_sub]
    simp only [Complex.ofReal_sub,Matrix.diagonal_sub]
  rw [h]
  have n (i) : 0 ≤ s i-s i*s i :=
    sub_nonneg.mpr (mul_le_of_le_one_right (nn i) (u i))
  exact (posSemidef_diagonal_iff.mpr (fun i => Complex.zero_le_real.mpr (n i))).mul_mul_conjTranspose_same _

/-- Orthogonal supports give a total population operator bounded by identity. -/
theorem perfect_sum {ρ : Fin 4 → M d d} (hρ : ∀ i, Density (ρ i))
    (ho : ∀ i j, i ≠ j → ρ i * ρ j = 0) :
    (1 - ∑ i, ρ i).PosSemidef := by
  let S := ∑ i, ρ i
  have ps : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (Finset.sum_nonneg fun i _ => (hρ i).1.nonneg)
  have sq : S*S = ∑ i, ρ i*ρ i := by
    unfold S
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_sum,Finset.sum_eq_single i]
    · intro j _ h; exact ho i j h.symm
    · simp
  have slack : (S-S*S).PosSemidef := by
    rw [sq,show S = ∑ i, ρ i from rfl,← Finset.sum_sub_distrib]
    exact Matrix.nonneg_iff_posSemidef.mp
      (Finset.sum_nonneg fun i _ => (density_slack (hρ i)).nonneg)
  have h := (posSemidef_conjTranspose_mul_self (1-S)).add slack
  rw [conjTranspose_sub,conjTranspose_one,ps.isHermitian.eq,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,sub_add_cancel] at h
  exact h

theorem perfect_cost {d k : ℕ} {γ : ℝ} (hg : 0 ≤ γ) {z : ℝ × ℝ}
    (hz : z ∈ singleRank (game d γ) k) (he : z.2 = 1) :
    1 - (k:ℝ)/4 ≤ z.1 := by
  obtain ⟨ρ,P,E,F,L,hρ,hp,hr,ho,hl,rfl⟩ := singleRank_iff.mp hz
  change paperSuccess ρ E F - γ*matchLoss ρ L = 1 at he
  have hs : paperSuccess ρ E F = 1 :=
    le_antisymm (success_le_one hρ ho) (by linarith only [he,mul_nonneg hg (loss_nonneg hρ hl)])
  have b := perfect_sum hρ (fun _ _ hij => perfect_orthogonal hρ ho hs hij)
  have p := posSemidef_conjTranspose_mul_self P
  rw [show Pᴴ=P from hp.isSelfAdjoint,show P*P=P from hp.isIdempotentElem] at p
  have r := pairing_nonneg p b
  rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re,projection_rank_trace hp,hr] at r
  change 1 - (k:ℝ)/4 ≤ paperCost P ρ
  unfold paperCost
  linarith only [r]

end
end Birrell.Five
