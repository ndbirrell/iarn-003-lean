module

public import Birrell.NineProposition
public import Birrell.NineUpper
public import Birrell.NineCycEigen

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}

/-- Table of sufficient bounds, with all three comparisons interpreted
as claims about the actual monitored game. -/
theorem windows :
    Window 0.000025 0.00558 0.00816 0.00824 ∧
    Window 0.00005 0.00502 0.00739 0.00754 ∧
    Window 0.0001 0.00418 0.00621 0.00650 ∧
    Window 0.0002 0.00289 0.00436 0.00493 ∧
    Window 0.0003 0.00181 0.00279 0.00366 ∧
    Window 0.0004 0.00085 0.00138 0.00253 ∧
    Window 0.0005 0 0.00006 0.00151 ∧
    (∀ {d D : ℕ} {v : ℝ}, d = D+2 → 4 ≤ d → 0 ≤ v → v ≤ 1 →
      Score d D 0.00066 v ∧ Play d D 0.00066 v p0 L0) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun dim hd => zero_row dim hd⟩
  · exact window_of_checks score25 exclude25 pair25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact window_of_checks score50 exclude50 pair50 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact window_of_checks score100 exclude100 pair100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact window_of_checks score200 exclude200 pair200 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact window_of_checks score300 exclude300 pair300 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact window_of_checks score400 exclude400 pair400 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact window_of_checks score500 exclude500 pair500 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The example at 100 alarms per million. -/
theorem example100 (dim : d = D+2) (hd : 4 ≤ d) (h : theta D v=0.005) :
    Score d D 0.0001 v ∧ ¬ Play d D 0.0001 v p0 L0 := by
  have j := windows.2.2.1 (v:=v) dim hd
  have g : (2:ℝ) ≤ D := by exact_mod_cast (by omega : 2 ≤ D)
  refine ⟨j.1 (by rw [h]; norm_num) ?_,j.2.1 (by rw [h]; norm_num)⟩
  unfold theta at h
  by_contra! f
  nlinarith

theorem examples :
    (Score 4 2 0.0001 0.005 ∧ ¬ Play 4 2 0.0001 0.005 p0 L0) ∧
    (Score 8 6 0.0001 (0.005/3) ∧ ¬ Play 8 6 0.0001 (0.005/3) p0 L0) :=
  ⟨example100 rfl le_rfl (by norm_num [theta]),
   example100 rfl (by decide) (by norm_num [theta])⟩

end
end Birrell.Nine
