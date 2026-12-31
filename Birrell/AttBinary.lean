module

public import Birrell.AttMean
public import Birrell.FivePad
public import Birrell.DecodeAppendix

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Att
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}

/-- The two binary readout conventions agree for every Hermitian contraction,
including nonprojective effects. -/
theorem observable_effects {W : M d d} (hw : BinaryObservable W) :
    BinaryEffects (plusEffect W) (plusEffect (-W)) ∧
      plusEffect W - plusEffect (-W) = W := by
  have pos {A : M d d} (o : BinaryObservable A) : (plusEffect A).PosSemidef := by
    unfold plusEffect
    apply PosSemidef.smul _ (by norm_num [Complex.nonneg_iff] : (0:ℂ) ≤ 2⁻¹)
    have h := isHermitian_one.add o.1
    have eig (i) : 0 ≤ h.eigenvalues i := by
      have b := (abs_le.mp (o.bounded h.eigenvectorUnitary i)).1
      have v := spectral_diag h
      rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,
        show (h.eigenvectorUnitary : M d d)ᴴ*(h.eigenvectorUnitary : M d d) = 1 from
          h.eigenvectorUnitary.property.1] at v
      rw [← Complex.ofReal_re (h.eigenvalues i),← Matrix.diagonal_apply_eq
        (fun j => (h.eigenvalues j : ℂ)) i,← v]
      simp only [Matrix.add_apply,Matrix.one_apply_eq,Complex.add_re,Complex.one_re]
      linarith
    rw [spectral_rep h,spectralMat]
    exact (posSemidef_diagonal_iff.mpr (fun i => Complex.zero_le_real.mpr (eig i))).mul_mul_conjTranspose_same _
  refine ⟨⟨pos hw,pos ⟨hw.1.neg, by rw [norm_neg]; exact hw.2⟩,?_⟩,?_⟩
  · unfold plusEffect
    rw [← smul_add,add_add_add_comm,add_neg_cancel,add_zero,← two_smul ℂ (1 : M d d),
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  · unfold plusEffect
    rw [← smul_sub,add_sub_add_left_eq_sub,sub_neg_eq_add,← two_smul ℂ W,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem score_identity {ρ : Fin 4 → M d d} {E F : Fin 3 → M d d}
    (hρ : ∀ i, Density (ρ i)) (he : ∀ j, BinaryEffects (E j) (F j)) :
    paperSuccess ρ E F = success (fun j => E j - F j) ρ := by
  have tr (i) : (withPrior ρ i).trace = 1/4 := by
    rw [withPrior,trace_smul,(hρ i).2,smul_eq_mul,mul_one]
  rw [paper_success_eq,binarySuccess,born_formula tr (fun j => (he j).2.2)]
  rfl

variable {γ e : ℝ}

theorem point_trial {z : ℝ × ℝ} (h : Point γ z) (e : ℝ) :
    ∃ p l, trial .mean .three e z.1 p l ∧ z.2 = p-γ*l := by
  obtain ⟨n,ρ,P,E,F,D,hρ,hp,hr,he,hd,rfl⟩ := h
  refine ⟨_,_,⟨n,ρ,P,fun j => E j-F j,D,hρ,hp,hr,fun j => (he j).observable,
    ⟨hd.1,hd.2.1,fun _ => hd.2.2⟩,by simp,rfl,rfl,rfl⟩,?_⟩
  rw [score_identity hρ he]

/-- Pad each four-dimensional record into the specified monitored game. -/
theorem record_rank (hd : 4 ≤ d) {c p l : ℝ} (h : PureTrial 4 .mean .three e c p l) (γ : ℝ) :
    (c,p-γ*l) ∈ Monitor.singleRank (Five.game d γ) 2 := by
  obtain ⟨A,P,O,D,ha,hp,hr,ho,hD,_,rfl,rfl,rfl⟩ := h
  have hρ (i) : Density (letters A i) := (Lat.rays_valid ha i).1
  have b j := observable_effects (ho j)
  obtain ⟨σ,Q,E,F,L,hs,hq,hk,he,hl,hc,hm,hu⟩ := Five.pad_game hd hρ hp hr
    (fun j => (b j).1) (L:=D) ⟨hD.1,hD.2.1,hD.2.2 rfl⟩
  apply Five.singleRank_iff.mpr
  refine ⟨σ,Q,E,F,L,hs,hq,hk,he,hl,?_⟩
  rw [hc,hm,hu,score_identity hρ (fun j => (b j).1),show
    (fun j => plusEffect (O j) - plusEffect (-O j)) = O from funext fun j => (b j).2]

end
end Birrell.Decode.Att
