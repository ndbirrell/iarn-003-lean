module

public import Birrell.LatTotalParse
public import Birrell.LatTotalRadius

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


variable {d : ℕ}
variable {ρ σ : Fin 4 → M d d} {P : M d d} {t : Fin 4 → ℝ} {q r : ℝ}

/-- Parseval on the plane and its cross block, retaining the dependence on
the length r of the mean Bloch vector before discarding it. -/
theorem total (h : Projected ρ P σ t q) (hr : 0 ≤ r) (rs : 2*sqF (avg σ) = 1+r^2) :
    let U := fun j => 2*sqF (P*part ρ j*P)+8*sqF (P*part ρ j*(1-P))
    (∑ j, 2*sqF (part σ j)) = 1-r^2 ∧
    (∑ j,U j) ≤ (∑ j, 2*sqF (part σ j))+(6+2*r)*q-7*q^2 ∧
    (∑ j,U j) ≤ 1+6*q := by
  intro U
  have k := parse_sigma h rs
  obtain ⟨a,b⟩ := compressed_mean h hr rs
  have z : (∑ j,U j) ≤ 2+4*q-6*q^2 - 2*sqF (avg σ - avg (tint t σ)) := blocks_total h
  exact ⟨k,by linarith only [a,z,k,rs],by linarith only [z,b,sq_nonneg q]⟩

end
end Birrell.Lat
