module

public import Birrell.StatConcentration
public import Birrell.StatNormal
public import Birrell.StatLower

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory Filter
noncomputable section

variable {ι : Type} [Fintype ι] {r g : ι → ℝ} {N m : ℕ} {α : ℝ} {Φ : ℝ → ℝ}

/-- Precisely the external uniform cdf approximation at the endpoint law
r or at its tilted law q. The positive scale is recorded explicitly. -/
def UniformBE (r g : ι → ℝ) (α : ℝ) (N : ℕ) (Φ : ℝ → ℝ) : Prop :=
  0 < logScale r g N ∧ ∀ x,
    |cdf (fun p : Fin N → ι => pathMass r p) (gap g α) x -
       Φ ((x - (N * meanLog r g - Real.log (1/α))) / logScale r g N)| ≤ deltaBE r g N

theorem UniformBE.approx (h : UniformBE r g α N Φ) (norm : NormalRef Φ) :
    ApproxAt r g α N Φ :=
  ⟨h.1, (abs_nonneg _).trans (h.2 0), norm.slope, h.2⟩

def correction (r g : ι → ℝ) (h : ℝ) (N : ℕ) :=
  Real.exp (-2*h) * (max 1 (∑ j, r j * (g j)⁻¹ ^ 2))^N

theorem terminal_eq (r : ι → ℝ) (hg : ∀ j, 0 < g j)
    (ha : 0 < α) (h : ℝ) (N : ℕ) :
    terminalCDF r g (1/α * Real.exp (-h)) N =
      cdf (fun p : Fin N → ι => pathMass r p) (gap g α) (-h) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have eq : gap g α x ≤ -h ↔ (∏ i, g (x i)) ≤ 1/α * Real.exp (-h) := by
    rw [← Real.exp_le_exp,exp_gap hg ha,one_div,← div_eq_inv_mul,
      le_div_iff₀ ha,mul_comm α]
  simp only [eq]

/-- The first-passage lower bound uses the untilted endpoint law.
The conclusion holds simultaneously for every shorter horizon. -/
theorem shortened (hr : ∀ j, 0 ≤ r j) (one : ∑ j, r j = 1)
    (hg : ∀ j, 0 < g j) (ha : 0 < α)
    (norm : NormalRef Φ) (app : UniformBE r g α N Φ)
    {h : ℝ} (margin : 0 ≤ Real.log (1/α) - h - N*meanLog r g + 2*logScale r g N)
    (hm : m ≤ N) :
    0.0215963 - deltaBE r g N - correction r g h N < miss r g (1/α) m := by
  have low := short_run_lower hr one hg (Real.exp_pos (-h)).le (1/α) hm
  rw [terminal_eq r hg ha,← Real.exp_natCast_mul,
      show (↑(2:ℕ):ℝ) * -h = -2*h by push_cast; ring] at low
  refine lt_of_lt_of_le (sub_lt_sub_right ?_ _) low
  have e : -2 ≤ (-h - (N*meanLog r g - Real.log (1/α))) / logScale r g N :=
    (le_div_iff₀ app.1).mpr (by linarith)
  have q := (abs_le.mp (app.2 (-h))).1
  have p := tail_numeric.trans_le (norm.tail.trans (norm.mono e))
  linarith only [p,q]

theorem baseline_lower_numbers {δ F p : ℝ}
    (lb : 0.0215963 - δ - F < p) :
    (δ < 0.00226947 → F < 0.00599215 → 0.01333 < p) ∧
    (δ < 0.00209217 → F < 0.00551657 → 0.01398 < p) := by
  constructor <;> intros <;> linarith

end
end Birrell.Stat
