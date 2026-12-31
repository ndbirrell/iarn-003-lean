module

public import Birrell.MonitorMix
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Convex.Integral

/-! Compactness of attainable tuples and arbitrary shared-seed laws. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}

open MeasureTheory Filter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Set E}

def mixtures (s : Set E) (n : ℕ) : Set E :=
  (fun x : (Fin n → ℝ) × (Fin n → E) => ∑ i, x.1 i • x.2 i) ''
    (weights n ×ˢ {z | ∀ i : Fin n, z i ∈ s})

/-- Finite shared randomness with at most dim(E)+1 nonzero branches
suffices. The index is allowed to be smaller for degenerate sets. -/
theorem finite_hull (s : Set E) :
    convexHull ℝ s = ⋃ n ∈ Finset.range (Module.finrank ℝ E + 2), mixtures s n := by
  ext x
  simp only [Set.mem_iUnion,exists_prop]
  constructor
  · intro hx
    obtain ⟨I,fi,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
    let e := (Fintype.equivFin I).symm
    have h : Fintype.card I ≤ Module.finrank ℝ E + 1 :=
      hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    refine ⟨Fintype.card I,Finset.mem_range.mpr (by omega),⟨w ∘ e,z ∘ e⟩,
      ⟨⟨fun i => (hw (e i)).le,(Equiv.sum_comp e w).trans hs⟩,?_⟩,?_⟩
    · intro i
      exact hz ⟨e i,rfl⟩
    · exact (Equiv.sum_comp e (fun i => w i • z i)).trans he
  · rintro ⟨n,_,⟨w,z⟩,⟨⟨hw,hs⟩,hz⟩,rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw i) hs
      (fun i _ => subset_convexHull ℝ s (hz i))

theorem compact_hull (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  rw [finite_hull]
  apply Finset.isCompact_biUnion
  intro n _
  have c : IsCompact {z : Fin n → E | ∀ i, z i ∈ s} := by
    have eq : {z : Fin n → E | ∀ i, z i ∈ s} = Set.univ.pi (fun _ => s) := by
      ext; simp [Set.mem_pi]
    rw [eq]
    exact isCompact_univ_pi fun _ => hs
  exact ((compact_weights _).prod c).image (by fun_prop)

/-- Averages under arbitrary probability laws belong to the same finite
convex hull. Only the observable tuple needs to be integrable. -/
theorem shared_average {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → E} (hs : IsCompact s)
    (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, f x ∈ s) :
    (∫ x, f x ∂μ) ∈ convexHull ℝ s :=
  (convex_convexHull ℝ s).integral_mem (compact_hull hs).isClosed
    (h.mono fun _ hx => subset_convexHull ℝ s hx) hf

end
end Birrell.Monitor
