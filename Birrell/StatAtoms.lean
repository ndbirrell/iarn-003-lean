module

public import Birrell.StatBox
public import Birrell.StatLog
public import Birrell.StatDesign

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory Filter
noncomputable section

/-- Keep the log enclosure, restore the exact endpoint mass. -/
def Box.raw (b : Box) (r : ℝ) : Box := {b with lo := r, hi := r}

variable {n : ℕ} {P : Plan n}

theorem raw_boxes (v : P.Valid) (t : ∀ i, P.target i ∈ Set.Ioo (0:ℝ) 1)
    (b : Endpoint n → Box)
    (logs : ∀ i, (b i).left ≤ Real.log (endpointG P i) ∧
      Real.log (endpointG P i) ≤ (b i).right) (i : Endpoint n) :
    ((b i).raw (endpointMass P i)).Contains (1 * endpointMass P i)
      (Real.log (endpointG P i)) := by
  rw [one_mul]
  exact ⟨endpoint_nn v (fun j => Set.Ioo_subset_Icc_self (t j)) i,le_rfl,le_rfl,logs i⟩

theorem tilted_boxes (v : P.Valid) (t : ∀ i, P.target i ∈ Set.Ioo (0:ℝ) 1)
    (b : Endpoint n → Box)
    (logs : ∀ i, (b i).left ≤ Real.log (endpointG P i) ∧
      Real.log (endpointG P i) ≤ (b i).right)
    (weights : ∀ i, 0 ≤ (b i).lo ∧ 0 ≤ (b i).hi ∧
      (b i).lo ^ 2 * endpointG P i ≤ endpointMass P i ^ 2 ∧
      endpointMass P i ^ 2 ≤ (b i).hi ^ 2 * endpointG P i) (i : Endpoint n) :
    let r := endpointMass P
    let g := endpointG P
    (b i).Contains (tiltK r g (1/2) * tilt r g (1/2) i) (Real.log (g i)) := by
  have hr := endpoint_nn v (fun j => Set.Ioo_subset_Icc_self (t j))
  exact Box.tilted (tilt_positive hr (endpoint_sum v) _ _) (endpoint_pos v i)
    (hr i) (weights i) (logs i)

end
end Birrell.Stat
