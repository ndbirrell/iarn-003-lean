module

public import Birrell.LatRoot
public import Birrell.LatLemma

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {γ z : ℝ}

/-- Paper 2, Proposition 12. The same strictly interior optimizer and the
same remainder constant work in every ambient dimension at least three. -/
theorem proposition12 (hg : 0 < γ) :
    ∃ z C : ℝ, Best γ z ∧ (∀ t, Best γ t → t = z) ∧
      0 < u z ∧ u z < umax ∧ HasDerivAt J (2*γ*u z) (u z) ∧ 0 < C ∧
      ∀ d : ℕ, 3 ≤ d →
        let f := Phi (game d γ) 2
        f 0 = payoff γ z ∧
        (∀ x, 0 ≤ x → x ≤ 1/200 →
          |f x - (f 0 + 4*γ*u z*Real.sqrt (x/3))| ≤ C*x) ∧
        Tendsto (fun x => (f x - f 0)/x) (𝓝[>] (0:ℝ)) atTop := by
  obtain ⟨z,h,_,_,w⟩ := unique_best hg
  obtain ⟨l,r,_,f⟩ := maximizer_stationary hg h.1 h.2.1 h.2.2
  refine ⟨z,max (1/2+8*γ) (err γ z),h,w,l,r,f,?_,fun d hd =>
    ⟨exact_value (by omega) hg h,fun x hx sm => root_error hd hg h hx sm,infinite_slope hd hg h⟩⟩
  exact lt_max_of_lt_left (by positivity)

end
end Birrell.Lat
