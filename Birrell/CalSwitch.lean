module

public import Birrell.CalMoments
public import Birrell.CalExamples

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}

def rare : ℝ := 1/50000
def population : ℝ := (4/5)*0 + (1/5)*(1/4)
def switched {N : ℕ} (x : Fin N → Option (Fin 4)) :=
  (1-rare)*pathMass (revised.mass ordinary) x + rare*pathMass (revised.mass high) x

/-- Each start in the high regime uses a fresh draw. The run-level
switch mixes the two laws on complete paths. -/
theorem high_law (i : Option (Fin 4)) :
    revised.mass high i =
      (4/5)*revised.mass ordinary i + (1/5)*revised.mass (7/8) i := by
  rw [show high = 4/5*ordinary+(1-4/5)*(7/8) by unfold high; ring,Plan.mass_mix]
  ring

theorem switch_law (N : ℕ) :
    (∀ x : Fin N → Option (Fin 4), 0 ≤ switched x) ∧
      ∑ x : Fin N → Option (Fin 4), switched x = 1 := by
  constructor
  · intro x
    apply add_nonneg
    · exact mul_nonneg (by norm_num [rare])
        (Finset.prod_nonneg fun i _ => revised_valid.mass_nn ordinary_range (x i))
    · exact mul_nonneg (by norm_num [rare])
        (Finset.prod_nonneg fun i _ => revised_valid.mass_nn high_range (x i))
  · unfold switched
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,path_sum,path_sum,
      revised_valid.mass_one,revised_valid.mass_one,one_pow]
    ring

open scoped Classical in
def reject (N : ℕ) :=
  ∑ x : Fin N → Option (Fin 4), if NoCross revised.mult 100000 x then 0 else switched x

theorem reject_formula (N : ℕ) :
    reject N = (1-rare)*(1-missRate revised ordinary N) + rare*(1-missRate revised high N) := by
  classical
  have e : reject N + ((1-rare)*missRate revised ordinary N+rare*missRate revised high N) = 1 := by
    refine Eq.trans ?_ (switch_law N).2
    unfold reject missRate miss
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp [switched]
  linarith only [e]

theorem switch_rejection : 0.0000199 < reject 1000000 := by
  have a : missRate revised ordinary 1000000 ≤ 1 :=
    (miss_prob (revised_valid.mass_nn ordinary_range)
      (revised_valid.mass_one _) _ _ _).2
  rw [reject_formula]
  unfold rare
  linarith only [high_miss,a]

/-- The same unconditional mean holds at every start. Conditioning on
a correct first binary result raises the second-start mean above it. -/
theorem history_gap :
    (1-rare)*0+rare*population = 0.000001 ∧
      0.000001 <
        (rare*revised.mass high (some 0)*population) /
        ((1-rare)*revised.mass ordinary (some 0)+rare*revised.mass high (some 0)) := by
  have f : ordinary < high := by
    have e : Real.sqrt 5 < 2.3 := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    unfold high ordinary
    linarith
  have a := ordinary_range.1
  have b := high_lower
  norm_num [Plan.mass,revised,rare,population]
  apply (lt_div_iff₀ (by linarith)).mpr
  linarith only [f]

/-- Physical strategies, their high-regime and across-run means, and
the exact first-passage comparison with the nominal level. -/
theorem persistent_switch :
    Ex.Witness 1 1 ordinary 0 ∧ Ex.Witness 1 1 (7/8) (1/4) ∧
    high = (4/5)*ordinary+(1/5)*(7/8) ∧ 0.7986 < high ∧
    (1-rare)*0+rare*population = 0.000001 ∧
    revised.K high < 0.999978914 ∧ missRate revised high 1000000 < 0.00000022 ∧
    (0.00001 : ℝ) < 0.0000199 ∧ 0.0000199 < reject 1000000 :=
  ⟨fixed_games.1,fixed_games.2,by unfold high; ring,high_lower,history_gap.1,
    revised_moment,high_miss,by norm_num,switch_rejection⟩

end
end Birrell.Cal
