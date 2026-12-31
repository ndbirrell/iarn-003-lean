module

public import Birrell.AttExtreme
public import Birrell.AttMaximum
public import Birrell.AttEquivalence

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Att
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Monitor
variable {e γ : ℝ} {d : ℕ}

/-- A maximum with at most four pure seeds, including their common weights
for the cost, binary probability and exclusion loss. -/
theorem finite_maximum (k : Count) (lo : 0 ≤ e) (γ : ℝ) :
    ∃ n ≤ 4, ∃ (w : Fin n → ℝ) (c p l : Fin n → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, PureTrial 4 .mean k e (c i) (p i) (l i)) ∧
      (∑ i, w i * c i) ≤ e ∧
      (∑ i, w i * p i) - γ * (∑ i, w i * l i) = optimum .mean k e γ := by
  obtain ⟨q,u,v,h,hq,hmax⟩ := mean_maximum k lo γ
  obtain ⟨n,hn,w,z,hw,hs,hz,he⟩ := finite_records h
  refine ⟨n,hn,w,fun i => (z i).1,fun i => (z i).2.1,fun i => (z i).2.2,hw,hs,hz,?_,?_⟩
  · have a := congrArg Prod.fst he
    rw [Prod.fst_sum] at a
    exact le_trans (le_of_eq a) hq
  · have a := congrArg Prod.snd he
    rw [Prod.snd_sum] at a
    have b := congrArg Prod.fst a
    have c := congrArg Prod.snd a
    rw [Prod.fst_sum] at b
    rw [Prod.snd_sum] at c
    rw [optimum,hmax.csSup_eq]
    exact congrArg₂ (fun p l : ℝ => p-γ*l) b c

theorem common_maximum (hd : 4 ≤ d) (lo : 0 ≤ e) (γ : ℝ) :
    IsGreatest (rankScores (Five.game d γ) 2 e) (optimum .mean .three e γ) ∧
    IsGreatest (scores γ e) (optimum .mean .three e γ) := by
  rw [(score_sets hd e γ).2,← (score_sets hd e γ).1]
  exact ⟨attainment _ _ lo _,attainment _ _ lo _⟩

/-- At zero penalty the common maximum is the binary ceiling. -/
theorem binary_ceiling (hd : 4 ≤ d) (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    IsGreatest (rankScores (Five.game d 0) 2 e) (R e) := by
  rw [← (score_sets hd e 0).1]
  refine ⟨⟨R e,L3 e,three_at_ceiling .mean lo hi,by ring⟩,?_⟩
  rintro _ ⟨p,l,h,rfl⟩
  simpa using h.ceiling lo hi

/-- The equality-constrained expression strictly underestimates the
penalised maximum in the whole subcritical interval. -/
theorem strict_comparison (hd : 4 ≤ d) (lo : 0 ≤ e) (lt : e < critical) (hg : 0 < γ) :
    R e - γ * L3 e < Phi (Five.game d γ) 2 e ∧ Phi (Five.game d γ) 2 e < R e := by
  rw [← (appendixC hd e γ).1]
  have h := theorem3_below .mean lo lt hg
  unfold optimizedGap at h
  constructor <;> linarith

private theorem root_interval {x a b : ℝ} (ha : 0 ≤ a) (lo : a^2 < x) (hi : x < b^2)
    (hb : 0 < b) : a < Real.sqrt x ∧ Real.sqrt x < b := by
  have hx : 0 ≤ x := le_trans (sq_nonneg a) lo.le
  constructor <;> nlinarith [Real.sq_sqrt hx,Real.sqrt_nonneg x]

/-- Outward rational bounds for the two rounded numbers in Appendix C. -/
theorem example_bounds :
    0.78957829723 < R 0.000784 ∧ R 0.000784 < 0.78957829724 ∧
    0.04664056939 < L3 0.000784 ∧ L3 0.000784 < 0.04664056940 := by
  have r := root_interval (x:=S 0.000784 / 3) (a:=0.57915659446) (b:=0.57915659448)
    (by norm_num) (by norm_num [S]) (by norm_num [S]) (by norm_num)
  have a := root_interval (x:=2*(1-0.000784)) (a:=1.413659081957) (b:=1.413659081958)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := root_interval (x:=2*0.000784) (a:=0.039597979746) (b:=0.039597979747)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let x := Real.sqrt (2*(1-0.000784))-1-Real.sqrt (2*0.000784)
  have hl : 0.374061102210 < x := by unfold x; linarith
  have hu : x < 0.374061102212 := by unfold x; linarith
  unfold R C L3
  refine ⟨by linarith,by linarith,?_⟩
  rw [max_eq_left (show 0 ≤ x by linarith)]
  change 0.04664056939 < x^2/3 ∧ x^2/3 < 0.04664056940
  constructor <;> nlinarith

theorem example_interpretation (hd : 4 ≤ d) (hg : 0 < γ) :
    IsGreatest (rankScores (Five.game d 0) 2 0.000784) (R 0.000784) ∧
    IsLeast {l | strategy .mean .three 0.000784 (R 0.000784) l} (L3 0.000784) ∧
    R 0.000784 - γ * L3 0.000784 < Phi (Five.game d γ) 2 0.000784 ∧
    Phi (Five.game d γ) 2 0.000784 < R 0.000784 := by
  have lo : (0:ℝ) ≤ 0.000784 := by norm_num
  have hi : (0.000784:ℝ) ≤ 1/2 := by norm_num
  exact ⟨binary_ceiling hd lo hi,theorem3_loss .mean lo hi,
    strict_comparison hd lo ((loss_threshold lo hi).1.mp (by linarith [example_bounds])) hg⟩

end
end Birrell.Decode.Att
