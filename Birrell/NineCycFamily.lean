module

public import Birrell.NineCycVector

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Matrix Lat.Trine
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
local notation "Mat" => M 3 3
local notation "Ket" => Fin 3 → ℂ
set_option maxHeartbeats 850000


variable {e z t : ℝ}

def amp (x : ℝ) := Real.sqrt x / Real.sqrt 3
def family (e z : ℝ) := letters (amp (A e z)) (amp (B e z)) (amp (C e))

private theorem amp_square {x : ℝ} (h : 0 ≤ x) : x = 3*(amp x)^2 := by
  rw [amp,div_pow,Real.sq_sqrt h,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

private theorem ab_nonneg (he' : e < 3/4) (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    0 < A e z ∧ 0 < B e z := by
  have c : 0 < 3-C e := by unfold C; linarith
  have b : 0 < 1-z := by linarith
  exact ⟨by unfold A; positivity, by
    rw [show B e z = (3-C e)*(1-z)/2 by unfold B A; ring]
    positivity⟩

private theorem amp_unit (he : 0 ≤ e) (he' : e < 3/4) (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    (amp (A e z))^2 + (amp (B e z))^2 + (amp (C e))^2 = 1 := by
  obtain ⟨a,b⟩ := ab_nonneg he' hz hz'
  have h : A e z + B e z + C e = 3 := by unfold B;ring
  linarith [amp_square a.le,amp_square b.le,amp_square (show 0 ≤ C e by unfold C; positivity)]

/-- Exact physical rates of Appendix E, up to but excluding cost 3/4.
The preparations and exclusion measurement also work at zero cost. -/
theorem family_data (he : 0 ≤ e) (he' : e < 3/4) (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    (∀ i, Density (family e z i)) ∧ IsStarProjection pl ∧ pl.rank = 2 ∧
    NullExclusion excl ∧ paperCost pl (family e z) = e ∧ matchLoss (family e z) excl = loss e z := by
  have u := amp_unit he he' hz hz'
  refine ⟨densities u,plane.1,plane.2,exclusion,?_,?_⟩
  · rw [family,Lat.Trine.cost u,← amp_square (show 0 ≤ C e by unfold C; positivity),C]
    ring
  · rw [family,Lat.Trine.loss,amp,amp,amp,← sub_div,← sub_div,div_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    rfl

theorem latitude_loss (he' : e < 3/4) (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    Real.sqrt (A e z) - Real.sqrt (B e z) = Real.sqrt (3-4*e) * Lat.u z := by
  obtain ⟨a,b⟩ := ab_nonneg he' hz hz'
  have c : 0 < 3-4*e := by linarith
  have s : B e z ≤ A e z := by
    unfold B A C
    nlinarith
  have r : 2*Real.sqrt (A e z)*Real.sqrt (B e z) = (3-4*e)*Lat.rad z := by
    apply (sq_eq_sq₀ (by positivity) (by unfold Lat.rad; positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt a.le,Real.sq_sqrt b.le,mul_pow,Lat.rad,
      Real.sq_sqrt (by nlinarith : 0 ≤ 1-z^2)]
    unfold B A C
    ring
  apply (sq_eq_sq₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt s)) (by unfold Lat.u; positivity)).mp
  rw [sub_sq,mul_pow,Real.sq_sqrt a.le,Real.sq_sqrt b.le,Real.sq_sqrt c.le,Lat.u_sq hz hz',r]
  unfold B C
  ring

/-- Exact value of all three biases for the four specified states. -/
theorem family_norm (he : 0 < e) (he' : e < 3/4) (hz : 0 ≤ z) (hz' : z ≤ 1/3)
    (hb : 1 < B e z) (ht : 0 < t) (h : eqn e z t) (i : Fin 3) :
    traceNorm (Lat.part (family e z) i) = t/2 := by
  obtain ⟨a,b⟩ := ab_nonneg he' hz hz'
  have c : 0 < C e := by unfold C; positivity
  exact trine_norm (amp_square a.le) (amp_square b.le) (amp_square c.le)
    (amp_unit he.le he' hz hz') a hb c ht h i

theorem family_optimal (he : 0 < e) (he' : e < 3/4) (hz : 0 ≤ z) (hz' : z ≤ 1/3)
    (hb : 1 < B e z) (ht : 0 < t) (h : eqn e z t) :
    IsGreatest {p : ℝ | ∃ E F : Fin 3 → Mat, (∀ j, BinaryEffects (E j) (F j)) ∧
      paperSuccess (family e z) E F = p} (1/2+t/4) := by
  have w := Lat.best_success (family_data he.le he' hz hz').1
  simp only [Fin.sum_univ_three, family_norm he he' hz hz' hb ht h] at w
  rwa [show (1:ℝ)/2+(t/2+t/2+t/2)/6 = 1/2+t/4 by ring] at w

end
end Birrell.Nine
