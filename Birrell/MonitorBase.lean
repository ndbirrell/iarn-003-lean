module

public import Birrell.PriceDomain

/-! Paper 2, Section II. Indices are zero-based. The extra rank t
ranges from 0 to D inclusive, giving rank d-D+t. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}

def slot (hd : D < d) (j : Fin D) : Fin d := ⟨d-D+j.val,by omega⟩

def missed (π : Fin D → ℝ) (t : Fin (D+1)) : ℝ :=
  ∑ j, if j.val < t.val then π j else 0

def uniform (D : ℕ) : Fin D → ℝ := fun _ => 1 / (D : ℝ)

def Prior (π : Fin D → ℝ) : Prop :=
  (∀ j, 0 < π j) ∧ Monotone π ∧ ∑ j, π j = 1

def Detector (S : M d d) (F σ : Fin D → M d d) : Prop :=
  S.PosSemidef ∧ (∀ j, (F j).PosSemidef) ∧ (1 - S - ∑ j, F j).PosSemidef ∧
    ∀ j, Density (σ j)

def auxError (π : Fin D → ℝ) (F σ : Fin D → M d d) : ℝ :=
  1 - ∑ j, π j * (F j * σ j).trace.re

def leading (V : unitary (M d d)) (k : ℕ) : M d d :=
  spectralMat V (fun i => if i.val < k then 1 else 0)


end
end Birrell.Monitor
