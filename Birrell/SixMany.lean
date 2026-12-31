module

public import Birrell.SixLottery
public import Birrell.SixGeometry

@[expose] public section
set_option autoImplicit false
namespace Birrell.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {γ M V : ℝ} {π : Fin D → ℝ}

/-- The two affine lower bounds and nonnegativity specify the exact
auxiliary error needed for perfect play. -/
def required (p q M : ℝ) := max 0 (max ((2-4*M)*p) (p+(1-4*M)*q))

theorem perfect_necessary (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D)
    (hg : 0 ≤ γ) (hm : 0 ≤ M) (hv : 0 ≤ V)
    (h : optimum (game d γ) π M V = 1) :
    required (low π hD) (nextPr π hD) M ≤ V := by
  obtain ⟨w,y,hw,hy,hc,he,hs⟩ := optimal_lottery (game d γ) (by omega) hp hm hv
  have step (t) (ht : 0 < w t) := perfect_lines dim hp hD hg (t := t) (hy t)
    (saturation (x := fun i => (y i).2) hw (fun i => rank_le_one hg (hy i))
      (hs.trans h).ge t ht)
  obtain ⟨p,q,_⟩ := first_pair hp hD
  refine max_le hv (max_le ?_ ?_)
  · have r := cost_line (x := fun i => (y i).1) hw
      (a := 2*low π hD) (b := 4*low π hD) (by positivity) hc he
      (fun t ht => (step t ht).1)
    linarith only [r]
  · have r := cost_line (x := fun i => (y i).1) hw
      (a := low π hD+nextPr π hD) (b := 4*nextPr π hD) (by positivity) hc he
      (fun t ht => (step t ht).2)
    linarith only [r]

/-- Above cost 1/2 rank two suffices. Below that cost, mix the two
adjacent ranks bracketing the available alarm budget. -/
theorem perfect_sufficient (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D)
    (γ : ℝ) (hm : 0 ≤ M) (h : required (low π hD) (nextPr π hD) M ≤ V) :
    1 ∈ monitorScores (game d γ) π M V := by
  rw [required,max_le_iff,max_le_iff] at h
  have r2 := pass_two dim hp (subset_convexHull ℝ _ (perfect_two γ (d := d) (by omega)))
  have r3 := pass_three dim hp hD
    (subset_convexHull ℝ _ (perfect_three γ (d := d) (by omega)))
  have r4 := pass_four dim hp hD γ
  by_cases l : 1/2 ≤ M
  · exact ⟨_,_,r2,l,h.1⟩
  by_cases m : 1/4 ≤ M
  · have r := mix r2 r3 (t := 2-4*M) (by linarith) (by linarith)
    rw [show blend 1 1 (2-4*M) = 1 by unfold blend; ring] at r
    refine ⟨_,_,r,?_,?_⟩
    · unfold blend; linarith
    · simpa [blend] using h.2.1
  · have r := mix r3 r4 (t := 1-4*M) (by linarith) (by linarith)
    rw [show blend 1 1 (1-4*M) = 1 by unfold blend; ring] at r
    refine ⟨_,_,r,?_,?_⟩
    · unfold blend; linarith
    · unfold blend; linarith only [h.2.2]

theorem many_threshold (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D)
    (hg : 0 ≤ γ) (hm : 0 ≤ M) (hv : 0 ≤ V) :
    optimum (game d γ) π M V = 1 ↔ required (low π hD) (nextPr π hD) M ≤ V := by
  refine ⟨perfect_necessary dim hp hD hg hm hv,fun h => ?_⟩
  exact le_antisymm (optimum_le_one (by omega) hp hg hm hv)
    ((monitor_maximum _ (by omega) hp hm hv).2 (perfect_sufficient dim hp hD γ hm h))

theorem uniform_threshold (dim : d = D+2) (hD : 2 ≤ D) (hg : 0 ≤ γ)
    (hm : 0 ≤ M) (hv : 0 ≤ V) :
    optimum (game d γ) (uniform D) M V = 1 ↔ 2 ≤ 4*M+D*V := by
  have dn : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  rw [many_threshold dim (uniform_prior (by omega)) hD hg hm hv]
  change required (1/(D:ℝ)) (1/(D:ℝ)) M ≤ V ↔ _
  rw [required,show 1/(D:ℝ)+(1-4*M)*(1/D) = (2-4*M)*(1/D) by ring,
    max_self,max_le_iff, and_iff_right hv,← mul_div_assoc,mul_one,div_le_iff₀ dn]
  constructor <;> intro h <;> linarith only [h]

/-- Paper 2, Proposition 7 in all dimensions at least four. The low and
nextPr functions pick the first and second ordered auxiliary probabilities. -/
theorem proposition7_many (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D)
    (hg : 0 < γ) (hm : M ∈ Set.Icc (0:ℝ) 1) (hv : V ∈ Set.Icc (0:ℝ) 1) :
    (optimum (game d γ) π M V = 1 ↔
      max 0 (max ((2-4*M)*low π hD) (low π hD+(1-4*M)*nextPr π hD)) ≤ V) ∧
    (optimum (game d γ) (uniform D) M V = 1 ↔ 2 ≤ 4*M+D*V) :=
  ⟨many_threshold dim hp hD hg.le hm.1 hv.1,uniform_threshold dim hD hg.le hm.1 hv.1⟩

end
end Birrell.Six
