module

public import Birrell.SixLottery
public import Birrell.SixGeometry

@[expose] public section
set_option autoImplicit false
namespace Birrell.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {π : Fin D → ℝ} {γ V a b : ℝ}

/-- At zero leakage the slope-six line is exact in rank three. -/
theorem three_zero_bound (hg : 0 ≤ γ) (hd : 3 ≤ d)
    {z : ℝ × ℝ} (hz : z ∈ rankPairs (game d γ) 3) (hc : z.1 = 0) :
    z.2 ≤ 7/8 := by
  have h : price (game d γ) 3 6 ≤ 7/8 := by
    apply (price_on_components (by decide) hd (by norm_num)).mpr
    intro x hx
    obtain ⟨ρ,P,E,F,L,hρ,hp,hr,he,hl,rfl⟩ := singleRank_iff.mp hx
    have l := lemma4 (ρ := ρ) (P := P) (E := E) (F := F)
      (fun i => (hρ i).1) (fun i => (hρ i).2) hp.isSelfAdjoint hp.isIdempotentElem hr
      (fun j => (he j).1) (fun j => (he j).2.1) (fun j => (he j).2.2)
    exact (sub_le_self _ (mul_nonneg hg (loss_nonneg hρ hl))).trans l.2.2.1
  have u := (price_le_iff _ (by decide) hd (by norm_num : (0:ℝ) ≤ 6)).mp h z hz
  simpa [hc] using u

theorem three_zero_point (γ : ℝ) (hd : 4 ≤ d) :
    ((0:ℝ),7/8) ∈ rankPairs (game d γ) 3 := by
  have h := B8_attainment (ι := Fin d) (by simpa using hd) (q := 0) le_rfl (by norm_num)
  rw [example_prices.2.2.2] at h
  obtain ⟨ρ,L,hρ,⟨⟨P,hp,hr,hc⟩,_⟩,⟨⟨E,F,he,hs⟩,_⟩,hl,hz⟩ := h
  exact subset_convexHull ℝ _ (singleRank_iff.mpr
    ⟨ρ,P,E,F,L,fun i => (hρ i).1,hp,hr,he,hl,by rw [hc,hs,hz,mul_zero,sub_zero]⟩)

theorem plane_zero_point (γ : ℝ) (hd : 2 ≤ d) :
    (0,Phi (game d γ) 2 0) ∈ rankPairs (game d γ) 2 := by
  obtain ⟨q,hq,hu⟩ := (rank_maximum (game d γ) (k := 2) (by decide) hd
    (x := 0) le_rfl).1
  have e := le_antisymm hu (show 0 ≤ q from (rank_cost hq).1)
  exact e ▸ hq

/-- Any increasing affine function majorizing the three displayed
points bounds every zero-alarm strategy, irrespective of other ranks. -/
theorem zero_support (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D) (hg : 0 ≤ γ)
    (hv : 0 ≤ V) (hb : 0 ≤ b) (h₂ : Phi (game d γ) 2 0 ≤ a)
    (h₃ : 7/8 ≤ a+b*low π hD) (h₄ : 1 ≤ a+b*(low π hD+nextPr π hD)) :
    optimum (game d γ) π 0 V ≤ a+b*V := by
  obtain ⟨w,y,hw,hy,hc,he,hs⟩ :=
    optimal_lottery (game d γ) (by omega) hp (M := 0) le_rfl hv
  rw [← hs]
  apply lottery_line hw hb he
  intro t ht
  have hx := hy t
  have zero : (y t).1 = 0 := by
    have h := (Finset.single_le_sum (f := fun i => w i*(y i).1)
      (fun i _ => mul_nonneg (hw.1 i) (rank_cost (hy i)).1)
      (Finset.mem_univ t)).trans hc
    exact le_antisymm (nonpos_of_mul_nonpos_right h ht) (rank_cost hx).1
  rw [show d-D=2 by omega] at hx
  by_cases l : t.val = 0
  · rw [l,Nat.add_zero] at hx
    have mt : missed π t = 0 := by rw [show t = 0 from Fin.ext l,missed_zero]
    rw [mt,mul_zero,add_zero]
    have m := rank_maximum (game d γ) (k := 2) (by decide) (by omega) (x := 0) le_rfl
    exact (m.2 ⟨(y t).1,hx,zero.le⟩).trans h₂
  by_cases u : t.val = 1
  · rw [u] at hx
    rw [missed_one π hD u]
    exact (three_zero_bound hg (by omega) hx zero).trans h₃
  exact (rank_le_one hg hx).trans (h₄.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (missed_many hp hD (by omega)) hb)))

end
end Birrell.Six
