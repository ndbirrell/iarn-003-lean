module

public import Birrell.FiveRank
public import Birrell.FivePad
public import Birrell.ComparisonFamilies
public import Birrell.QutritUpper
public import Birrell.QutritExample

@[expose] public section
set_option autoImplicit false
namespace Birrell.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d k : ℕ} {γ a b : ℝ}

/-- Every four-dimensional point at fixed rank occurs with the same
score and leakage in every larger ambient dimension. -/
theorem four_subset (hd : 4 ≤ d) :
    singleRank (game 4 γ) k ⊆ singleRank (game d γ) k := by
  intro z hz
  obtain ⟨ρ,P,E,F,L,hρ,hp,hr,he,hl,rfl⟩ := singleRank_iff.mp hz
  obtain ⟨σ,Q,A,B,R,hσ,hq,hk,ho,hm,c,l,p⟩ := pad_game hd hρ hp hr he hl
  exact singleRank_iff.mpr ⟨σ,Q,A,B,R,hσ,hq,hk,ho,hm,by rw [c,l,p]⟩

theorem full_cost {ρ : Fin 4 → M d d} (hρ : ∀ i, Density (ρ i)) :
    paperCost 1 ρ = 0 := by
  rw [paperCost,Matrix.one_mul,trace_sum]
  norm_num [fun i => (hρ i).2]

/-- At q=1/4 in the equal-overlap family the four states are orthogonal.
Keep the decoder and the exclusion POVM and pass the entire span. -/
theorem four_point (γ : ℝ) (hd : 4 ≤ d) :
    (0,1) ∈ singleRank (game d γ) 4 := by
  apply four_subset hd
  have h := B7_attainment (ι := Fin 4) (by simp) (q := 1/4) (by norm_num) le_rfl
  have w : equalOverlap (1/4) = 1 := by
    have sq : Real.sqrt 16 = 4 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    norm_num [equalOverlap,sq]
  rw [w] at h
  obtain ⟨ρ,L,hρ,_,⟨⟨E,F,he,hs⟩,_⟩,hl,hz⟩ := h
  exact singleRank_iff.mpr ⟨ρ,1,E,F,L,fun i => (hρ i).1,.one _,by simp,he,hl,by
    rw [full_cost (fun i => (hρ i).1),hs,hz,mul_zero,sub_zero]⟩

theorem qutrit_point (γ : ℝ) : (0,7/8) ∈ singleRank (game 3 γ) 3 := by
  obtain ⟨ρ,E,F,L,hρ,he,hs,hl,ht,z,_,hm⟩ := qutrit_attainment
  have hn : NullExclusion L := ⟨hl,ht,2,z⟩
  have hz : matchLoss ρ L = 0 := by rw [matchLoss,← Complex.re_sum,hm]; rfl
  exact singleRank_iff.mpr ⟨ρ,1,E,F,L,hρ,.one _,by simp,he,hn,by
    rw [full_cost hρ,hs,hz,mul_zero,sub_zero]⟩

theorem zero_cost_price {G : Game d} (lo : 0 < k) (hi : k ≤ d) (hb : 0 ≤ b)
    (h : (0,a) ∈ singleRank G k) : a ≤ price G k b := by
  have u := (price_on_components lo hi hb).mp
    (le_refl (price G k b)) (0,a) h
  simpa using u

theorem price_four (hd : 4 ≤ d) (hg : 0 ≤ γ) (hb : 0 ≤ b) :
    price (game d γ) 4 b = 1 :=
  le_antisymm (any_price_le_one (by decide) hd hg hb)
    (zero_cost_price (by decide) hd hb (four_point γ hd))

theorem price_qutrit (hg : 0 ≤ γ) (hb : 0 ≤ b) :
    price (game 3 γ) 3 b = 7/8 := by
  apply le_antisymm _ (zero_cost_price (by decide) le_rfl hb (qutrit_point γ))
  apply (price_on_components (by decide) le_rfl hb).mpr
  intro z hz
  obtain ⟨ρ,P,E,F,L,hρ,hp,_,he,hl,rfl⟩ := singleRank_iff.mp hz
  have s := theorem3_upper (ρ := ρ) (E := E) (F := F)
    (fun i => (hρ i).1) (fun i => (hρ i).2)
    (fun j => (he j).1) (fun j => (he j).2.1) (fun j => (he j).2.2)
  exact (sub_le_self _ (mul_nonneg hg (loss_nonneg hρ hl))).trans
    (s.trans (le_add_of_nonneg_right (mul_nonneg hb (cost_mem_unit hρ hp).1)))

end
end Birrell.Five
