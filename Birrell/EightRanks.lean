module

public import Birrell.EightActive

@[expose] public section
set_option autoImplicit false
namespace Birrell.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {γ M V θ y : ℝ} {w x : Fin (D+1) → ℝ}

theorem weights_zero (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 ≤ γ)
    (htv : θ = D*V/2) (had : Admissible (uniform D) 0 V w x)
    (hs : (∑ i, w i*Phi (game d γ) (d-D+i.val) (x i)) = twoValue d γ θ 0) :
    Weights24 w θ := by
  let a := Phi (game d γ) 2 0
  have ha : a < 1 := (zero_plane_bounds (d := d) hd hg).2.trans (by norm_num)
  apply weights_of_separation dim hd hg ha (b := 0) le_rfl htv had
  · intro i l
    have h := (Finset.single_le_sum (f := fun j => w j*x j)
      (fun j _ => mul_nonneg (had.1.1 j) (had.2.1 j).1)
      (Finset.mem_univ i)).trans had.2.2.1
    rw [le_antisymm (nonpos_of_mul_nonpos_right h l) (had.2.1 i).1]
    exact separated_zero hd hg
  · rw [hs,twoValue,htv]
    unfold a
    ring

theorem weights_supported (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 ≤ γ)
    (htv : θ = D*V/2) (hy : 0 < y) (hmy : M = (1-θ)*y)
    {b : ℝ} (hb : 19/20 ≤ b) (h : Supports d γ y b)
    (had : Admissible (uniform D) M V w x)
    (hs : (∑ i, w i*Phi (game d γ) (d-D+i.val) (x i)) = twoValue d γ θ y) :
    Weights24 w θ := by
  have ha := intercept_lt_one (d := d) (by omega) hg hy hb
  apply weights_of_separation dim hd hg ha (by linarith : 0 ≤ b) htv had
  · intro i _
    exact ⟨h.line _ (had.2.1 i),middle_strict hd hg hb h.line (had.2.1 i)⟩
  · rw [hs,twoValue,hmy,htv]
    ring

/-- Strengthening of Theorem 8 for the rank envelope. Whenever either
clause applies, every maximizing lottery has exactly the prescribed
weights, including the degenerate case of a zero auxiliary budget. -/
theorem theorem8_ranks (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 < γ)
    (hm : M ∈ Set.Icc (0:ℝ) 1) (hv : V ∈ Set.Icc (0:ℝ) 1)
    (lt : (D:ℝ)*V/2 < 1) :
    let θ := (D:ℝ)*V/2
    let y := M/(1-θ)
    (y ∈ Set.Icc (0:ℝ) (21/1000) ∨
      (y ∈ Set.Ioo (0:ℝ) 1 ∧ ∃ b : ℝ, 19/20 ≤ b ∧ Supports d γ y b)) →
    ∀ w x, Admissible (uniform D) M V w x →
      (∑ i, w i*Phi (game d γ) (d-D+i.val) (x i)) = optimum (game d γ) (uniform D) M V →
      Weights24 w θ := by
  intro θ y range w x had hs
  have ht : θ ∈ Set.Ico (0:ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hv.1) (by norm_num),lt⟩
  have hmy : M = (1-θ)*y := (mul_div_cancel₀ _ (sub_pos.mpr lt).ne').symm
  rcases range with hy|⟨hy,b,hb,h⟩
  · have s := hs.trans (common_interval dim hd hg hm.1 hv ht rfl hy hmy)
    rcases hy.1.eq_or_lt with e|pos
    · have z : M = 0 := by rw [hmy,← e,mul_zero]
      rw [← e] at s
      rw [z] at had
      exact weights_zero dim hd hg.le rfl had s
    · obtain ⟨b,hb,h⟩ := steep_support hd hg.le pos hy.2
      exact weights_supported dim hd hg.le rfl pos hmy hb.le h had s
  · have s := hs.trans (supported_formula dim hd hg hm.1 hv.1 ht rfl hy hmy hb h)
    exact weights_supported dim hd hg.le rfl hy.1 hmy hb h had s

end
end Birrell.Eight
