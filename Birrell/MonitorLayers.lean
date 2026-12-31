module

public import Birrell.MonitorBase

/-! Spectral flags and a finite layer decomposition of a pass effect.
The ranks in the lottery never drop below d-D. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d D : ℕ}

private theorem spectral_back (V : unitary (M d d)) (s : Fin d → ℝ) :
    (V : M d d)ᴴ * spectralMat V s * V = Matrix.diagonal (fun i => (s i : ℂ)) := by
  have h : (V : M d d)ᴴ * V = 1 := V.property.1
  rw [spectralMat, ← Matrix.mul_assoc, ← Matrix.mul_assoc,h,Matrix.one_mul,
    Matrix.mul_assoc,h,Matrix.mul_one]

theorem sorted_effect {S : M d d} (hp : S.PosSemidef) (hq : (1-S).PosSemidef) :
    ∃ (V : unitary (M d d)) (s : Fin d → ℝ), S = spectralMat V s ∧ Antitone s ∧
      ∀ i, s i ∈ Set.Icc (0:ℝ) 1 := by
  let h := hp.isHermitian
  let W : M d d := h.eigenvectorUnitary
  let f := finCongr (Fintype.card_fin d).symm
  let e : Equiv.Perm (Fin d) := f.trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  let U := W.submatrix id e
  have hu : U ∈ unitary (M d d) := by
    constructor
    · change Uᴴ * U = 1
      unfold U
      rw [conjTranspose_submatrix, ← submatrix_mul _ _ e id e Function.bijective_id,
        show Wᴴ * W = 1 from h.eigenvectorUnitary.property.1,submatrix_one_equiv]
    · change U * Uᴴ = 1
      unfold U
      rw [conjTranspose_submatrix,submatrix_mul_equiv,
        show W * Wᴴ = 1 from h.eigenvectorUnitary.property.2]
      rfl
  let V : unitary (M d d) := ⟨U,hu⟩
  let s := fun i => h.eigenvalues (e i)
  have rep : S = spectralMat V s := by
    let B := Matrix.diagonal (fun i => (h.eigenvalues i : ℂ))
    have eq : Matrix.diagonal (fun i => (s i : ℂ)) = B.submatrix e e := by
      unfold B
      rw [submatrix_diagonal_equiv]; rfl
    rw [spectralMat,eq]
    change S = U * _ * Uᴴ
    unfold U
    rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]
    exact spectral_rep h
  refine ⟨V,s,rep,?_,?_⟩
  · have sorted (i) : s i = h.eigenvalues₀ (f i) := by
      simp [s,Matrix.IsHermitian.eigenvalues,e]
    intro i j hij
    rw [sorted,sorted]
    exact h.eigenvalues₀_antitone (show f i ≤ f j from hij)
  · intro i
    have u := hq.conjTranspose_mul_mul_same (V : M d d)
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,rep,spectral_back,
      show (V : M d d)ᴴ * V = 1 from V.property.1] at u
    have b := (Complex.nonneg_iff.mp (u.diag_nonneg (i := i))).1
    exact ⟨hp.eigenvalues_nonneg (e i), by simpa using b⟩

theorem leading_rank (V : unitary (M d d)) {k : ℕ} (hk : k ≤ d) :
    IsStarProjection (leading V k) ∧ (leading V k).rank = k := by
  have hp : IsStarProjection (leading V k) := by
    refine ⟨?_,spectral_herm V _⟩
    change leading V k * leading V k = leading V k
    unfold leading
    rw [spectral_mul]
    apply congrArg (spectralMat V)
    funext i
    split <;> simp
  refine ⟨hp,?_⟩
  have hr := projection_rank_trace hp
  rw [leading,spectral_trace,Complex.ofReal_re,Finset.sum_boole,Fin.card_filter_val_lt,
    min_eq_right hk] at hr
  exact Nat.cast_injective (R := ℝ) hr.symm

theorem sorted_projector {P : M d d} (hp : IsStarProjection P) :
    ∃ V : unitary (M d d), P = leading V P.rank := by
  have pos {Q : M d d} (hq : IsStarProjection Q) : Q.PosSemidef := by
    have p := posSemidef_conjTranspose_mul_self Q
    rw [show Qᴴ = Q from hq.isSelfAdjoint,show Q * Q = Q from hq.isIdempotentElem] at p
    exact p
  obtain ⟨V,s,h,hs,hb⟩ := sorted_effect (pos hp) (pos hp.one_sub)
  have binary (i) : s i = 0 ∨ s i = 1 := by
    have sq : P * P = P := hp.isIdempotentElem
    rw [h,spectral_mul] at sq
    have e := congrArg (fun B => (V : M d d)ᴴ * B * V) sq
    rw [spectral_back,spectral_back] at e
    have k := congrArg (fun B : M d d => (B i i).re) e
    simp only [diagonal_apply_eq,Complex.ofReal_re] at k
    have z : s i * (s i - 1) = 0 := by rw [mul_sub,k,mul_one,sub_self]
    exact (mul_eq_zero.mp z).imp_right sub_eq_zero.mp
  have form (i) : s i = if s i = 1 then 1 else 0 := by
    rcases binary i with h|h <;> simp [h]
  have card : (Finset.univ.filter (fun i => s i = 1)).card = P.rank := by
    have t := projection_rank_trace hp
    conv_lhs at t => rw [h]
    rw [spectral_trace,Complex.ofReal_re,Finset.sum_congr rfl (fun i _ => form i),
      Finset.sum_boole] at t
    exact_mod_cast t
  have pre (i j) (le : j ≤ i) (hi : s i = 1) : s j = 1 :=
    le_antisymm (hb j).2 (hi.symm.trans_le (hs le))
  refine ⟨V,?_⟩
  unfold leading
  conv_lhs => rw [h]
  apply congrArg (spectralMat V)
  funext i
  rw [← card]
  simp only [Fin.lt_card_filter_univ_iff_apply_of_imp _ pre]
  exact form i

private theorem telescope (n : ℕ) (g : ℕ → ℝ) :
    (∑ t : Fin n, (g t.val - g (t.val + 1))) = g 0 - g n := by
  exact (Fin.sum_univ_eq_sum_range (fun i => g i - g (i + 1)) n).trans
    (Finset.sum_range_sub' g n)

/-- A distribution on the prefix length with prescribed inclusion
probabilities. Consecutive equal values simply give zero weights. -/
theorem prefix_lottery (a : Fin D → ℝ) (ha : Antitone a)
    (hb : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) :
    ∃ w : Fin (D+1) → ℝ, (∀ t, 0 ≤ w t) ∧ (∑ t, w t) = 1 ∧
      ∀ j : Fin D, (∑ t : Fin (D+1), if j.val < t.val then w t else 0) = a j := by
  let g : ℕ → ℝ := fun i =>
    if i = 0 then 1 else if hi : i - 1 < D then a ⟨i - 1,hi⟩ else 0
  have bot : g 0 = 1 := by simp [g]
  have top : g (D+1) = 0 := by simp [g]
  have val (j : Fin D) : g (j.val + 1) = a j := by simp [g,j.isLt]
  let w : Fin (D+1) → ℝ := fun t => g t.val - g (t.val+1)
  refine ⟨w,?_,(telescope (D+1) g).trans (by rw [top,bot,sub_zero]),?_⟩
  · intro t
    unfold w
    apply sub_nonneg.mpr
    by_cases h0 : t.val = 0
    · rw [h0,bot]
      by_cases h : 0 < D
      · rw [show g (0+1) = a ⟨0,h⟩ from val ⟨0,h⟩]
        exact (hb _).2
      · have he : D = 0 := by omega
        rw [show 0+1 = D+1 by omega,top]
        exact zero_le_one
    · let i : Fin D := ⟨t.val-1,by omega⟩
      have eq : g t.val = a i := by
        have e : i.val+1 = t.val := by unfold i; simp; omega
        rw [← e,val]
      rw [eq]
      by_cases h : t.val < D
      · have vx : g (t.val+1) = a ⟨t.val,h⟩ := val ⟨t.val,h⟩
        rw [vx]
        exact ha (show i ≤ ⟨t.val,h⟩ from Nat.sub_le _ _)
      · rw [show t.val + 1 = D + 1 by omega,top]
        exact (hb _).1
  · intro j
    let f : ℕ → ℝ := fun i => g (max (j.val+1) i)
    have e (t : Fin (D+1)) :
        (if j.val < t.val then w t else 0) = f t.val - f (t.val+1) := by
      unfold f w
      split
      · rename_i h
        rw [max_eq_right h,max_eq_right (by omega)]
      · rw [max_eq_left (by omega),max_eq_left (by omega),sub_self]
    simp_rw [e]
    rw [telescope]
    unfold f
    rw [max_eq_left (Nat.zero_le _),max_eq_right (by omega),val,top,sub_zero]

/-- Discrete layer cake. Raising the first d-D eigenvalues to one yields
a dominating mixture and does not change any of the D tail probabilities. -/
theorem layers (hd : D < d) (V : unitary (M d d)) {s : Fin d → ℝ}
    (ho : Antitone s) (hb : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) :
    ∃ w : Fin (D+1) → ℝ, (∀ t, 0 ≤ w t) ∧ (∑ t, w t) = 1 ∧
      (∀ j : Fin D, (∑ t : Fin (D+1), if j.val < t.val then w t else 0) = s (slot hd j)) ∧
      ((∑ t : Fin (D+1), (↑(w t) : ℂ) • leading V (d-D+t.val)) - spectralMat V s).PosSemidef := by
  have h : Antitone (fun j => s (slot hd j)) :=
    fun _ _ le => ho (Nat.add_le_add_left le _)
  obtain ⟨w,hw,hs,ht⟩ := prefix_lottery _ h (fun j => hb (slot hd j))
  refine ⟨w,hw,hs,ht,?_⟩
  let b := fun i : Fin d => ∑ t : Fin (D+1), if i.val < d-D+t.val then w t else 0
  have above (i : Fin d) : s i ≤ b i := by
    by_cases hi : i.val < d-D
    · have e : b i = 1 := by
        unfold b
        simp only [show ∀ t : Fin (D+1), i.val < d-D+t.val from fun _ => by omega,
          ↓reduceIte,hs]
      exact (hb i).2.trans_eq e.symm
    · let j : Fin D := ⟨i.val-(d-D),by omega⟩
      have hij : slot hd j = i := by ext; simp [slot,j]; omega
      rw [← hij,← ht j]
      simp [b,slot]
  have mix : (∑ t : Fin (D+1), (↑(w t) : ℂ) • leading V (d-D+t.val)) = spectralMat V b := by
    let c := fun (t : Fin (D+1)) (i : Fin d) => (if i.val < d-D+t.val then 1 else 0 : ℝ)
    have e (t : Fin (D+1)) : (↑(w t) : ℂ) • leading V (d-D+t.val) =
        (V : M d d) * ((↑(w t) : ℂ) • Matrix.diagonal fun i => (c t i : ℂ)) * (V : M d d)ᴴ := by
      rw [leading,spectralMat,← Matrix.smul_mul,← Matrix.mul_smul]
    simp_rw [e]
    rw [← Matrix.sum_mul,← Matrix.mul_sum,spectralMat]
    congr 2
    ext i l
    by_cases hi : i = l
    · subst l
      simp only [Matrix.sum_apply,Matrix.smul_apply,diagonal_apply_eq,b,c,Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro t _
      split <;> simp
    · simp [Matrix.sum_apply,hi]
  rw [mix,spectralMat,spectralMat,← Matrix.sub_mul,← Matrix.mul_sub,Matrix.diagonal_sub]
  apply PosSemidef.mul_mul_conjTranspose_same
  apply posSemidef_diagonal_iff.mpr
  intro i
  simpa using (show s i ≤ b i from above i)

end
end Birrell.Monitor
