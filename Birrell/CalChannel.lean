module

public import Birrell.CalChannelMap

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Five Monitor
variable {n d D : ℕ}

/-- Pull back an arbitrary finite POVM to the transmitted system. -/
theorem pull_povm (Q : Channel d n) {ι : Type} [Fintype ι] {H : ι → M n n}
    (pos : ∀ j, (H j).PosSemidef) (tot : ∑ j, H j = 1) :
    (∀ j, ((Q.pull ∘ H) j).PosSemidef) ∧ (∑ j, (Q.pull ∘ H) j) = 1 := by
  refine ⟨fun j => Q.pos (pos j),?_⟩
  simp only [Function.comp_apply,← map_sum,tot,Q.unital]

/-- The original three internal outcomes still suffice. Their
classical naming probabilities are unchanged. -/
theorem pull_simulation (Q : Channel d n) {L : Fin 4 → M n n}
    (h : Simulated L) : Simulated (Q.pull ∘ L) := by
  obtain ⟨G,w,p,t,hp,ht,rfl⟩ := h
  obtain ⟨u,v⟩ := pull_povm Q p t
  refine ⟨Q.pull ∘ G,w,u,v,hp,ht,?_⟩
  funext i
  simp only [Function.comp_apply,process,map_sum,map_smul]

variable {ρ : Fin 4 → M d d} {σ : Fin D → M d d}
    {E F : Fin 3 → M n n} {L : Fin 4 → M n n} {S : M n n} {H : Fin D → M n n}

theorem pull_detector (Q : Channel d n) (aux : ∀ i, Density (σ i))
    (det : Detector S H (Q.push ∘ σ)) :
    Detector (Q.pull S) (Q.pull ∘ H) σ := by
  refine ⟨Q.pos det.1,fun j => Q.pos (det.2.1 j),?_,aux⟩
  simpa only [map_sub,map_sum,Q.unital,Function.comp_apply] using Q.pos det.2.2.1

theorem pull_success (Q : Channel d n) :
    paperSuccess ρ (Q.pull ∘ E) (Q.pull ∘ F) = paperSuccess (Q.push ∘ ρ) E F := by
  have eq (j : Fin 3) (i : Fin 4) :
      correctEffect (Q.pull ∘ E) (Q.pull ∘ F) j i = Q.pull (correctEffect E F j i) := by
    fin_cases j <;> fin_cases i <;> rfl
  simp only [paperSuccess,eq,Q.born,Function.comp_apply]

theorem pull_cost (Q : Channel d n) :
    paperCost (Q.pull S) ρ = paperCost S (Q.push ∘ ρ) := by
  simp only [paperCost,Matrix.mul_sum,trace_sum,Q.born,Function.comp_apply]

/-- A fixed handoff channel for *both* classes permits a single
receiver on its input system with all four rates preserved. -/
theorem handoff (Q : Channel d n) (aux : ∀ i, Density (σ i))
    (binary : ∀ i, BinaryEffects (E i) (F i)) (sim : Simulated L)
    (det : Detector S H (Q.push ∘ σ)) (ρ : Fin 4 → M d d) :
    (∀ i, BinaryEffects ((Q.pull ∘ E) i) ((Q.pull ∘ F) i)) ∧
    Simulated (Q.pull ∘ L) ∧ Detector (Q.pull S) (Q.pull ∘ H) σ ∧
    paperCost (Q.pull S) ρ = paperCost S (Q.push ∘ ρ) ∧
    (∀ π, auxError π (Q.pull ∘ H) σ = auxError π H (Q.push ∘ σ)) ∧
    paperSuccess ρ (Q.pull ∘ E) (Q.pull ∘ F) = paperSuccess (Q.push ∘ ρ) E F ∧
    matchLoss ρ (Q.pull ∘ L) = matchLoss (Q.push ∘ ρ) L := by
  refine ⟨fun i => ⟨Q.pos (binary i).1,Q.pos (binary i).2.1,?_⟩,
    pull_simulation Q sim,pull_detector Q aux det,pull_cost Q,?_,pull_success Q,?_⟩
  · simp only [Function.comp_apply,← map_add,(binary i).2.2,Q.unital]
  · intro π
    simp only [auxError,Function.comp_apply,Q.born]
  · simp only [matchLoss,Function.comp_apply,Q.born]

/-- The four rates therefore belong to the existing finite-dimensional
model in input dimension d, regardless of the output dimension n. -/
theorem handoff_trial (Q : Channel d n) (game : ∀ i, Density (ρ i)) (aux : ∀ i, Density (σ i))
    (binary : ∀ i, BinaryEffects (E i) (F i)) (sim : Simulated L)
    (det : Detector S H (Q.push ∘ σ)) :
    (paperCost S (Q.push ∘ ρ),auxError (uniform D) H (Q.push ∘ σ),
      paperSuccess (Q.push ∘ ρ) E F,matchLoss (Q.push ∘ ρ) L) ∈ Nine.trials d D Simulated := by
  obtain ⟨b,r,h,m,v,p,l⟩ := handoff Q aux binary sim det ρ
  refine ⟨ρ,Q.pull ∘ E,Q.pull ∘ F,Q.pull ∘ L,Q.pull S,Q.pull ∘ H,σ,game,b,r,h,?_⟩
  rw [m,v,p,l]

end
end Birrell.Cal
