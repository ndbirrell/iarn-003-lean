module

public import Birrell.LatPlane
public import Birrell.LatEnvelope

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {γ z : ℝ}

def Best (γ z : ℝ) := 0 ≤ z ∧ z ≤ 1/3 ∧ ∀ y, 0 ≤ y → y ≤ 1/3 → payoff γ y ≤ payoff γ z
def err (γ z : ℝ) := 1.52 + γ*u z + 200*|1-payoff γ z|

theorem upper (hd : 2 ≤ d) (hg : 0 < γ) (hz : Best γ z) {x : ℝ} (hx : 0 ≤ x) :
    Phi (game d γ) 2 x ≤ payoff γ z + 4*γ*u z*Real.sqrt (x/3) + err γ z*x := by
  apply rank_upper hd (by unfold u;positivity) (by unfold err u;positivity) _ x hx
  intro ρ P E F D h p r e l
  have a := fun i => (h i).1
  have b := cost_nn a p
  exact ⟨b,upper_small hg hz.1 hz.2.1 hz.2.2 b (loss_nonneg a l)
    (small_cost h p r e l) (success_le_one a e)⟩

/-- Appendix A, global recipe in the plane-line interface of Theorem 5.
The checks apply to arbitrary components before taking any mixtures. -/
theorem global_line (hd : 2 ≤ d) (hg : 0 < γ) {a h : ℝ} (ha : 0 < a) (ht : a < umax)
    (hh : 0 < h)
    (check1 : 1/2+Real.sqrt 3/6+(1/2+Real.sqrt 3/2)*(1/200) ≤ ia γ a h + ib a h*(1/200))
    (check2 : 1/2+Real.sqrt 3/2 ≤ ib a h) : PlaneLine d γ (ia γ a h) (ib a h) := by
  have n : 0 ≤ ib a h := le_trans (by positivity) check2
  have p : PureBound d γ (under (ia γ a h) 0 (ib a h)) := by
    intro ρ P E F D r pp pr he l
    have a' := fun i => (r i).1
    have t := cost_nn a' pp
    refine ⟨t,?_⟩
    simpa using recipe hg ha ht hh t (loss_nonneg a' l) (small_cost r pp pr he l)
      (binary_global r pp pr he) check1 check2
  intro x hx
  simpa using rank_upper hd le_rfl n p x hx.1

end
end Birrell.Lat
