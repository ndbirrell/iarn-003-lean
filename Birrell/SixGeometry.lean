module

public import Birrell.FiveUniform
public import Birrell.DecodeAppendix

/-! Orthogonal success points and the bounds on the plane at zero leakage. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- Opposite answers in a common spectral basis sum to the identity. -/
private theorem complementary (V : unitary (M 4 4)) (s : Fin 4 → ℝ)
    (h : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) :
    BinaryEffects (spectralMat V s) (spectralMat V (fun i => 1-s i)) := by
  refine ⟨spec_pos _ (fun i => (h i).1),spec_pos _ (fun i => sub_nonneg.mpr (h i).2),?_⟩
  unfold spectralMat
  rw [← Matrix.add_mul,← Matrix.mul_add,Matrix.diagonal_add]
  have e : (fun i => (s i : ℂ) + ((1-s i:ℝ) : ℂ)) = (fun _ => 1) := by
    funext i; simp
  rw [e,Matrix.diagonal_one,Matrix.mul_one]
  exact V.property.2

/-- The same four orthogonal letters work at every rank. The exclusion
measurement uses two outcomes and returns a label in the opposite half
of the first partition. -/
theorem perfect_axes (γ : ℝ) {k : ℕ} (hk : k ≤ 4) :
    (1 - (k:ℝ)/4,1) ∈ singleRank (game 4 γ) k := by
  let V : unitary (M 4 4) := 1
  let s : Fin 3 → Fin 4 → ℝ := ![![1,1,0,0],![1,0,1,0],![1,0,0,1]]
  let E := fun j => spectralMat V (s j)
  let F := fun j => spectralMat V (fun i => 1-s j i)
  let L : Fin 4 → M 4 4 := ![F 0,0,E 0,0]
  have he (j) : BinaryEffects (E j) (F j) :=
    complementary V _ (by intro i; fin_cases j <;> fin_cases i <;> norm_num [s])
  have hl : NullExclusion L := by
    refine ⟨?_,?_,1,rfl⟩
    · intro i
      fin_cases i
      · exact (he 0).2.1
      · exact PosSemidef.zero
      · exact (he 0).1
      · exact PosSemidef.zero
    · simpa [L,Fin.sum_univ_four,add_comm] using (he 0).2.2
  have hscore : paperSuccess (axis V) E F = 1 := by
    have hit (j : Fin 3) (i : Fin 4) :
        correctEffect E F j i * axis V i = axis V i := by
      fin_cases j <;> fin_cases i <;> simp [correctEffect,E,F,axis_action,s]
    norm_num [paperSuccess,hit,fun i => (axis_density V i).2]
  have hloss : matchLoss (axis V) L = 0 := by
    simp [matchLoss,Fin.sum_univ_four,L,E,F,axis_action,s]
  have sum : ∑ i, axis V i = 1 := by
    unfold axis spectralMat
    rw [← Matrix.sum_mul,← Matrix.mul_sum]
    have e : (∑ a : Fin 4, Matrix.diagonal (fun i : Fin 4 => ((if i = a then 1 else 0 : ℝ) : ℂ))) =
        (1 : M 4 4) := by
      ext i j : 2
      by_cases h : i=j
      · subst j; simp [Matrix.sum_apply,apply_ite Complex.ofReal]
      · simp [Matrix.sum_apply,Matrix.one_apply_ne h,h]
    rw [e,Matrix.mul_one]
    exact V.property.2
  obtain ⟨hp,hr⟩ := leading_rank V hk
  refine singleRank_iff.mpr ⟨axis V,leading V k,E,F,L,axis_density V,hp,hr,he,hl,?_⟩
  rw [paperCost,sum,Matrix.mul_one,projection_rank_trace hp,hr,hscore,hloss,mul_zero,sub_zero]

theorem perfect_two (γ : ℝ) {d : ℕ} (hd : 4 ≤ d) :
    (1/2,1) ∈ singleRank (game d γ) 2 := by
  apply four_subset hd
  convert perfect_axes γ (k := 2) (by decide) using 1
  norm_num

theorem perfect_three (γ : ℝ) {d : ℕ} (hd : 4 ≤ d) :
    (1/4,1) ∈ singleRank (game d γ) 3 := by
  apply four_subset hd
  convert perfect_axes γ (k := 3) (by decide) using 1
  norm_num

/-- The trine-pole construction is strictly above three quarters.
The tangent to the binary ceiling at zero gives the other strict bound. -/
theorem zero_plane_bounds {γ : ℝ} {d : ℕ} (hd : 4 ≤ d) (hg : 0 ≤ γ) :
    3/4 < Phi (game d γ) 2 0 ∧ Phi (game d γ) 2 0 < 7/8 := by
  have h2 : 2 ≤ d := by omega
  constructor
  · obtain ⟨ρ,P,E,F,L,hρ,hp,hr,he,hl,hc,hz,hs⟩ := plane_witness
    have h : ((0:ℝ),paperSuccess ρ E F) ∈ singleRank (game 4 γ) 2 :=
      singleRank_iff.mpr ⟨ρ,P,E,F,L,hρ,hp,hr,he,hl,by rw [hc,hz,mul_zero,sub_zero]⟩
    refine lt_of_lt_of_le (show 3/4 < paperSuccess ρ E F by linarith only [hs]) ?_
    exact (rank_maximum _ (by decide) h2 le_rfl).2
      ⟨_,subset_convexHull ℝ _ (four_subset hd h),le_rfl⟩
  · have cs : (Decode.C 0)^2 = 1/3 := by
      rw [Decode.C_sq (by rfl) (by norm_num)]
      norm_num [Decode.S]
    have cp : 0 < Decode.C 0 := by unfold Decode.C Decode.S; positivity
    let b := 8/(12*Decode.C 0)
    have hb : 0 ≤ b := by unfold b; positivity
    have hi : price (game d γ) 2 b ≤ Decode.R 0 := by
      apply (price_on_components (by decide) h2 hb).mpr
      intro z hz
      obtain ⟨ρ,P,E,F,L,hρ,hp,hr,he,hl,rfl⟩ := singleRank_iff.mp hz
      apply le_trans (sub_le_self _ (mul_nonneg hg (loss_nonneg hρ hl)))
      change paperSuccess ρ E F ≤ Decode.R 0 + b*paperCost P ρ
      rw [← sub_le_iff_le_add',show b=8/(12*Decode.C 0) by rfl,
        div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      have t := Decode.binary_line (e := 0) le_rfl (by norm_num) hρ hp hr he
      linarith only [t]
    have u := (price_iff_line (by decide) h2 hb).mp hi 0 (by norm_num)
    rw [mul_zero,add_zero] at u
    apply u.trans_lt
    unfold Decode.R
    nlinarith only [cs,sq_nonneg (Decode.C 0-3/4)]

end
end Birrell.Five
