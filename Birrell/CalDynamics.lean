module

public import Birrell.CalDynTrace
public import Birrell.CalDynIntegral

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace
noncomputable section

variable {n : ℕ} {R ρ : M n n} {s h : ℝ}

/-- A purified preparation on a finite-dimensional register. The bound
concerns the actual Hamiltonian coupling into the exterior of R ⊗ I.
Continuity to the endpoints suffices. -/
def HasPreparation (R ρ : M n n) (s h : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (T : ℝ) (H : ℝ → Matrix (Fin n × ι) (Fin n × ι) ℂ)
    (ψ : ℝ → EuclideanSpace ℂ (Fin n × ι)),
    let P := extended ι R
    0 ≤ T ∧ ρ = reducedState (ψ T) ∧ ContinuousOn ψ (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Ioo 0 T, (H t).IsHermitian) ∧
      (∀ t ∈ Set.Ioo 0 T, HasDerivAt ψ ((-Complex.I) • (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Fin n × ι)) (H t) (ψ t)) t) ∧
      (∀ t ∈ Set.Icc 0 T, ‖ψ t‖ = 1) ∧
      ‖(Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Fin n × ι)) (1-P) (ψ 0)‖ ≤ s ∧
      IntervalIntegrable (fun t => ‖(1-P)*H t*P‖) volume 0 T ∧
      (∫ t in (0:ℝ)..T, ‖(1-P)*H t*P‖) ≤ h

theorem HasPreparation.bound (prep : HasPreparation R ρ s h) (r : IsStarProjection R) :
    projectorCost R ρ ≤ min 1 ((s+h)^2) := by
  obtain ⟨ι,f,i,T,H,ψ,ht,rfl,c,herm,evol,unit,start,hi,cap⟩ := prep
  have u := unit T ⟨ht,le_rfl⟩
  apply le_min
  · exact sub_le_self _ (pairing_nonneg (Lat.star_pos r) (reduced_density u).1)
  · rw [reduced_exterior r u]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (exterior_amplitude (extended_proj r) ht c herm evol unit start hi cap) 2

end
end Birrell.Cal
