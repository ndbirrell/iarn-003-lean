module

public import Birrell.AttCompact
public import Birrell.MonitorHull

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Att
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set (ℝ × E)}

/-- Allow a larger declared cost, keeping all other coordinates fixed. -/
def above (s : Set (ℝ × E)) := {x : ℝ × E | ∃ q ≤ x.1, (q,x.2) ∈ s}

theorem convex_above (h : Convex ℝ s) : Convex ℝ (above s) := by
  rintro ⟨c,x⟩ ⟨p,hp,hx⟩ ⟨d,y⟩ ⟨q,hq,hy⟩ a b ha hb hab
  exact ⟨a*p+b*q,add_le_add (mul_le_mul_of_nonneg_left hp ha)
    (mul_le_mul_of_nonneg_left hq hb),h hx hy ha hb hab⟩

omit [NormedSpace ℝ E] in
theorem closed_above (h : IsCompact s) : IsClosed (above s) := by
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp h
  let t := {z : s × (ℝ × E) | z.1.val.1 ≤ z.2.1 ∧ z.1.val.2 = z.2.2}
  have eq : above s = Prod.snd '' t := by
    ext x
    constructor
    · rintro ⟨c,hc,hs⟩
      exact ⟨(⟨(c,x.2),hs⟩,x),⟨hc,rfl⟩,rfl⟩
    · rintro ⟨⟨⟨⟨c,y⟩,hs⟩,x⟩,⟨hc,hy⟩,rfl⟩
      exact ⟨c,hc,by change y = x.2 at hy; rwa [← hy]⟩
  rw [eq]
  apply isClosedMap_snd_of_compactSpace
  unfold t
  exact (isClosed_le (f := fun z : s × (ℝ × E) => z.1.val.1)
    (g := fun z => z.2.1) (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (f := fun z : s × (ℝ × E) => z.1.val.2)
      (g := fun z => z.2.2) (by fun_prop) (by fun_prop))

end

def hull (d : ℕ) (ν : Budget) (k : Count) (e : ℝ) :=
  convexHull ℝ (records d ν k e)

variable {d : ℕ} {ν : Budget} {k : Count} {e : ℝ}

theorem compact_hull : IsCompact (hull d ν k e) :=
  Monitor.compact_hull (compact_records _ _ _ _)

theorem convex_hull : Convex ℝ (hull d ν k e) := convex_convexHull _ _

/-- Four deterministic records suffice for any point of the three-coordinate hull. -/
theorem finite_records {x : ℝ × ℝ × ℝ} (h : x ∈ hull d ν k e) :
    ∃ n ≤ 4, ∃ (w : Fin n → ℝ) (z : Fin n → ℝ × ℝ × ℝ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ records d ν k e) ∧
      ∑ i, w i • z i = x := by
  rw [hull,Monitor.finite_hull] at h
  simp only [Set.mem_iUnion,exists_prop] at h
  obtain ⟨n,hn,⟨w,z⟩,⟨⟨hw,hs⟩,hz⟩,hx⟩ := h
  refine ⟨n,?_,w,z,hw,hs,hz,hx⟩
  simp [Module.finrank_prod] at hn
  omega

end
end Birrell.Decode.Att
