module

public import Birrell.EightSlope

@[expose] public section
set_option autoImplicit false
namespace Birrell.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {γ M V θ y b : ℝ}

/-- The Theorem 1 lottery supplies a feasible monitored procedure
in the original, fixed-dimensional game. -/
theorem mixture_lower (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 ≤ γ)
    (hm : 0 ≤ M) (hv : 0 ≤ V) (ht : θ ∈ Set.Icc (0:ℝ) 1) (htv : θ = D*V/2)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hmy : M = (1-θ)*y) :
    twoValue d γ θ y ≤ optimum (game d γ) (uniform D) M V := by
  have hp : Prior (uniform D) := uniform_prior (by omega)
  exact (theorem1 (game d γ) (by omega) hp hm hv).2.2
    (noThree_subset (two_rank_mem dim hd hg ht htv hy hmy))

/-- On a supported budget the price of the auxiliary errors in Theorem 5
gives exactly the score of the two-rank lottery. -/
theorem mixture_upper (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 < γ)
    (hm : 0 ≤ M) (hv : 0 ≤ V) (htv : θ = D*V/2)
    (hy : 0 < y) (hmy : M = (1-θ)*y)
    (hb : 19/20 ≤ b) (h : Supports d γ y b) :
    optimum (game d γ) (uniform D) M V ≤ twoValue d γ θ y := by
  let a := Phi (game d γ) 2 y - b*y
  have ha : a < 1 := intercept_lt_one (by omega) hg.le hy hb
  have nb : 0 ≤ b := by linarith
  have good : Valid (game d γ) (uniform D) a b ((1-a)*D/2) :=
    ((theorem5 dim hg nb h.line).1 hd ha hb).1
  have nc : 0 ≤ (1-a)*D/2 := by have := sub_pos.mpr ha; positivity
  have hp : Prior (uniform D) := uniform_prior (by omega)
  obtain ⟨m,v,hz,hM,hV⟩ := (monitor_maximum (game d γ) (by omega) hp hm hv).1
  have s : optimum (game d γ) (uniform D) M V ≤ a+b*m+(1-a)*D/2*v := good _ hz
  calc
    _ ≤ a+b*M+(1-a)*D/2*V := s.trans (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM nb)) (mul_le_mul_of_nonneg_left hV nc))
    _ = twoValue d γ θ y := by rw [hmy,htv,twoValue]; unfold a; ring

/-- The general supporting-line clause, allowing equality at slope 19/20. -/
theorem supported_formula (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 < γ)
    (hm : 0 ≤ M) (hv : 0 ≤ V) (ht : θ ∈ Set.Ico (0:ℝ) 1) (htv : θ = D*V/2)
    (hy : y ∈ Set.Ioo (0:ℝ) 1) (hmy : M = (1-θ)*y)
    (hb : 19/20 ≤ b) (h : Supports d γ y b) :
    optimum (game d γ) (uniform D) M V = twoValue d γ θ y :=
  le_antisymm (mixture_upper dim hd hg hm hv htv hy.1 hmy hb h)
    (mixture_lower dim hd hg.le hm hv ⟨ht.1,ht.2.le⟩ htv ⟨hy.1.le,hy.2.le⟩ hmy)

/-- Zero adjusted budget uses Corollary 6 directly. No finite support
at the left endpoint is assumed. -/
theorem common_interval (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 < γ)
    (hm : 0 ≤ M) (hv : V ∈ Set.Icc (0:ℝ) 1)
    (ht : θ ∈ Set.Ico (0:ℝ) 1) (htv : θ = D*V/2)
    (hy : y ∈ Set.Icc (0:ℝ) (21/1000)) (hmy : M = (1-θ)*y) :
    optimum (game d γ) (uniform D) M V = twoValue d γ θ y := by
  rcases hy.1.eq_or_lt with e|l
  · have m : M = 0 := by rw [hmy,← e,mul_zero]
    have z := uniform_zero dim (by omega) hg.le hv
    dsimp only at z
    rw [← htv,min_eq_right ht.2.le] at z
    rw [m,z,twoValue,← e,add_comm]
  · obtain ⟨s,hs,h⟩ := steep_support hd hg.le l hy.2
    exact supported_formula dim hd hg hm hv.1 ht htv
      ⟨l,by linarith only [hy.2]⟩ hmy hs.le h

/-- Paper 2, Theorem 8. A common penalty-independent interval for all
dimensions at least four, and the full supporting-slope criterion. -/
theorem theorem8 (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 < γ)
    (hm : M ∈ Set.Icc (0:ℝ) 1) (hv : V ∈ Set.Icc (0:ℝ) 1)
    (lt : (D:ℝ)*V/2 < 1) :
    let θ := (D:ℝ)*V/2
    let y := M/(1-θ)
    (y ∈ Set.Icc (0:ℝ) (21/1000) →
      optimum (game d γ) (uniform D) M V = θ+(1-θ)*Phi (game d γ) 2 y) ∧
    (y ∈ Set.Ioo (0:ℝ) 1 →
      (∃ b : ℝ, 19/20 ≤ b ∧ ∀ x ∈ Set.Icc (0:ℝ) 1,
        Phi (game d γ) 2 x ≤ Phi (game d γ) 2 y + b*(x-y)) →
      optimum (game d γ) (uniform D) M V = θ+(1-θ)*Phi (game d γ) 2 y) := by
  intro θ y
  have ht : θ ∈ Set.Ico (0:ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hv.1) (by norm_num),lt⟩
  have hmy : M = (1-θ)*y := (mul_div_cancel₀ _ (sub_pos.mpr lt).ne').symm
  refine ⟨fun hy => common_interval dim hd hg hm.1 hv ht rfl hy hmy,?_⟩
  rintro hy ⟨s,hb,hs⟩
  exact supported_formula dim hd hg hm.1 hv.1 ht rfl hy hmy hb hs

/-- The complementary case avoids division by a nonpositive denominator. -/
theorem full_auxiliary_budget (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 ≤ γ)
    (hm : 0 ≤ M) (hv : 0 ≤ V) (ht : 1 ≤ (D:ℝ)*V/2) :
    optimum (game d γ) (uniform D) M V = 1 :=
  (uniform_threshold dim (by omega) hg hm hv).mpr (by linarith)

end
end Birrell.Eight
