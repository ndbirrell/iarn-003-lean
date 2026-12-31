module

public import Birrell.DecodeAppendix
public import Birrell.FiveExtremes

@[expose] public section
set_option autoImplicit false
namespace Birrell.Eight
open Monitor Five
noncomputable section

/-- The Appendix C tangent gives a global line on rank-two components,
including those with cost above x. Its nonnegative slope permits a
budget inequality after mixing in the prescribed dimension. -/
theorem phi_ceiling {d : ℕ} (hd : 2 ≤ d) {γ x : ℝ} (hg : 0 ≤ γ)
    (lo : 0 ≤ x) (hi : x ≤ 1/2) : Phi (game d γ) 2 x ≤ Decode.R x := by
  have cp : 0 < Decode.C x := Real.sqrt_pos.mpr (by unfold Decode.S; nlinarith)
  let b := 8*(1-2*x)/(12*Decode.C x)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have line : price (game d γ) 2 b ≤ Decode.R x - b*x := by
    apply (price_on_components (by decide) hd hb).mpr
    intro z hz
    obtain ⟨ρ,P,E,F,L,hρ,hp,hr,he,hl,rfl⟩ := singleRank_iff.mp hz
    apply le_trans (sub_le_self _ (mul_nonneg hg (loss_nonneg hρ hl)))
    have aux : paperSuccess ρ E F - Decode.R x ≤ b * (paperCost P ρ - x) := by
      unfold b
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
      exact Decode.binary_line lo hi hρ hp hr he
    change paperSuccess ρ E F ≤ Decode.R x - b*x + b*paperCost P ρ
    linarith only [aux]
  have u := (price_iff_line (by decide) hd hb).mp line x ⟨lo,by linarith⟩
  rwa [sub_add_cancel] at u

/-- The zero-loss witness at cost 71/1675 remains feasible for any
penalty in each fixed ambient dimension at least four. -/
theorem phi_witness {d : ℕ} (hd : 4 ≤ d) (γ : ℝ) :
    Decode.pStar ≤ Phi (game d γ) 2 Decode.eStar := by
  obtain ⟨ρ,P,E,F,L,hρ,hp,hr,hc,he,hs,hl,hz⟩ := Decode.AppendixC_witness
  have h : (Decode.eStar,paperSuccess ρ E F) ∈ singleRank (game 4 γ) 2 :=
    singleRank_iff.mpr ⟨ρ,P,E,F,L,hρ,hp,hr,he,hl,by rw [hc,hz,mul_zero,sub_zero]⟩
  have mx := rank_maximum (game d γ) (k := 2) (by decide) (by omega)
    (x := Decode.eStar) (by norm_num [Decode.eStar])
  exact hs.trans (mx.2 ⟨_,subset_convexHull ℝ _ (four_subset hd h),le_rfl⟩)

end
end Birrell.Eight
