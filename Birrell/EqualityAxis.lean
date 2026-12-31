module

public import Birrell.EqualityEffects

/-! The distinguished input can be identified from the states alone. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix

def AxisLetter (ρ : Fin 4 → M 3 3) (k : Fin 4) : Prop :=
  ∀ i : Fin 4, i ≠ k → ρ k * ρ i = 0

variable {ρ : Fin 4 → M 3 3} {k : Fin 4}

theorem trine_pure (g : TrineLetters (ρ ∘ relabel k)) (i : Fin 4) :
    RayProjector (ρ i) := by
  unfold TrineLetters at g
  obtain ⟨j,rfl⟩ := (relabel k).surjective i
  cases j using Fin.cases with
  | zero => exact g.axis
  | succ j => exact g.rays j

/-- The other three inputs have nonzero pairwise overlap, so the input
orthogonal to all the others is unique. -/
theorem trine_axis_iff (g : TrineLetters (ρ ∘ relabel k)) (i : Fin 4) :
    AxisLetter ρ i ↔ i = k := by
  unfold TrineLetters at g
  constructor
  · intro h
    obtain ⟨j,rfl⟩ := (relabel k).surjective i
    cases j using Fin.cases with
    | zero => exact relabel_zero k
    | succ j =>
      obtain ⟨l,hl⟩ := exists_ne j
      have ne : relabel k l.succ ≠ relabel k j.succ :=
        (relabel k).injective.ne (Fin.succ_injective _ |>.ne hl)
      have hov : (ρ (relabel k j.succ) * ρ (relabel k l.succ)).trace = 1/4 :=
        g.overlap hl.symm
      rw [h _ ne,trace_zero] at hov
      norm_num at hov
  · rintro rfl v hv
    obtain ⟨j,rfl⟩ := (relabel i).surjective v
    cases j using Fin.cases with
    | zero => exact (hv (relabel_zero i)).elim
    | succ j => simpa only [Function.comp_apply,relabel_zero] using g.orthogonal j

end Birrell
