module

public import Birrell.PriceDomain

/-! Comparison constructions in Appendix B. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

section
variable {X : Type} [TopologicalSpace X] {A B : X → Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
private theorem closed_pos (h : Continuous A) :
    IsClosed {x | (A x).PosSemidef} := by
  simp only [← Matrix.nonneg_iff_posSemidef]
  exact isClosed_le continuous_const h

omit [DecidableEq ι] in
private theorem closed_density (h : Continuous A) :
    IsClosed {x | Density (A x)} :=
  (closed_pos h).inter (isClosed_eq h.matrix_trace continuous_const)

omit [Fintype ι] in
private theorem closed_effects (ha : Continuous A) (hb : Continuous B) :
    IsClosed {x | BinaryEffects (A x) (B x)} :=
  (closed_pos ha).inter ((closed_pos hb).inter (isClosed_eq (ha.add hb) continuous_const))

private theorem closed_projection (ha : Continuous A) :
    IsClosed {x | IsStarProjection (A x) ∧ (A x).rank = 3} := by
  have eq : {x | IsStarProjection (A x) ∧ (A x).rank = 3} =
      {x | A x * A x = A x ∧ (A x)ᴴ = A x ∧ (A x).trace.re = 3} := by
    ext x
    constructor
    · rintro ⟨hp,hr⟩
      exact ⟨hp.isIdempotentElem,hp.isSelfAdjoint,by rw [projection_rank_trace hp,hr]; norm_num⟩
    · rintro ⟨hs,hh,ht⟩
      have hp : IsStarProjection (A x) := ⟨hs,hh⟩
      rw [projection_rank_trace hp] at ht
      exact ⟨hp,by exact_mod_cast ht⟩
  rw [eq]
  exact (isClosed_eq (ha.mul ha) ha).inter ((isClosed_eq ha.matrix_conjTranspose ha).inter
    (isClosed_eq (Complex.continuous_re.comp ha.matrix_trace) continuous_const))

omit [Fintype ι] in
private theorem closed_exclusion {D : X → Fin 4 → Mat} (h : Continuous D) :
    IsClosed {x | NullExclusion (D x)} := by
  have hd (i) : Continuous (fun x => D x i) := (continuous_apply i).comp h
  have h1 : IsClosed {x | ∀ i, (D x i).PosSemidef} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => closed_pos (hd i)
  have h2 : IsClosed {x | ∃ i, D x i = 0} := by
    rw [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq (hd i) continuous_const
  exact h1.inter ((isClosed_eq (continuous_finsetSum _ fun i _ => hd i) continuous_const).inter h2)
end

/-- The rank constraint is closed on the projection locus. The omitted
label is a finite union of closed choices. -/
theorem compact_price_domain (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsCompact (priceDomain ι) := by
  have h1 : IsClosed {x : PriceData ι | ∀ i, Density (x.1 i)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => closed_density (A := fun x : PriceData ι => x.1 i) (by fun_prop)
  have h3 : IsClosed {x : PriceData ι |
      ∀ j, BinaryEffects (x.2.2.1 j) (x.2.2.2.1 j)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => closed_effects (A := fun x : PriceData ι => x.2.2.1 j) (B := fun x => x.2.2.2.1 j) (by fun_prop) (by fun_prop)
  have h4 : IsClosed {x : PriceData ι | NullExclusion x.2.2.2.2} :=
    closed_exclusion (D := fun x : PriceData ι => x.2.2.2.2) (by fun_prop)
  have h2 := closed_projection (A := fun x : PriceData ι => x.2.1) (by fun_prop)
  have hc : IsClosed (priceDomain ι) := by
    have e : priceDomain ι = {x : PriceData ι | (∀ i, Density (x.1 i)) ∧
        (IsStarProjection x.2.1 ∧ x.2.1.rank = 3) ∧
        (∀ j, BinaryEffects (x.2.2.1 j) (x.2.2.2.1 j)) ∧ NullExclusion x.2.2.2.2} := by
      ext x; simp only [priceDomain,Set.mem_ofPred_eq,and_assoc]
    rw [e]
    exact h1.inter (h2.inter (h3.inter h4))
  apply (isCompact_closedBall (0 : PriceData ι) (1 + (Fintype.card ι : ℝ))).of_isClosed_subset hc
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact price_domain_bound hx

end
end Birrell
