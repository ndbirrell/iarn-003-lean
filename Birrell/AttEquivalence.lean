module

public import Birrell.AttReduction
public import Birrell.AttBinary

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Att
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Monitor

variable {e γ : ℝ} {d : ℕ}

/-- Retain cost and combine the two scores with the same penalty on each seed. -/
def project (γ : ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (z.1,z.2.1-γ*z.2.2)
  map_add' x y := by
    ext <;> simp
    ring
  map_smul' r x := by
    ext <;> simp
    ring

/-- Paper 1 strategies can be played in any specified dimension at least four. -/
theorem to_rank (hd : 4 ≤ d) :
    attainable .mean .three e γ ⊆ rankScores (Five.game d γ) 2 e := by
  rintro _ ⟨p,l,h,rfl⟩
  obtain ⟨q,hq,hs⟩ := mean_iff.mp h
  have u : project γ '' hull 4 .mean .three e ⊆ rankPairs (Five.game d γ) 2 := by
    rw [hull,LinearMap.image_convexHull]
    apply convexHull_mono
    rintro _ ⟨x,hx,rfl⟩
    exact record_rank hd hx γ
  exact ⟨q,u ⟨(q,p,l),hs,rfl⟩,hq⟩

/-- A convex combination of fixed-dimensional plays gives a probability
law of cost and score in the Appendix C formulation. -/
theorem to_scores (d : ℕ) :
    rankScores (Five.game d γ) 2 e ⊆ scores γ e := by
  rintro r ⟨q,h,hq⟩
  obtain ⟨μ,hμ,hi,hs,he⟩ := hull_law h
  have eq : (q,r) = (∫ x,x.1 ∂μ, ∫ x,x.2 ∂μ) := by
    rw [he,← integral_pair hi.fst hi.snd]
  simp only [Prod.mk.injEq] at eq
  refine ⟨μ,hμ,hi.fst,hi.snd,?_,eq.1 ▸ hq,eq.2⟩
  filter_upwards [hs] with z hz
  exact ⟨d,Five.singleRank_iff.mp hz⟩

/-- Even when only the two scalar coordinates are measurable, the law
has a finite realisation. No choice of matrices as a measurable function
of the reported pair is required. -/
theorem from_scores : scores γ e ⊆ attainable .mean .three e γ := by
  rintro _ ⟨μ,hμ,ic,ip,ht,hc,rfl⟩
  let s := project γ '' hull 4 .mean .three e
  have co : IsCompact s := compact_hull.image (project γ).continuous_of_finiteDimensional
  have cv : Convex ℝ s := convex_hull.linear_image (project γ)
  have hh : ∀ᵐ z ∂μ, z ∈ above s := by
    filter_upwards [ht] with z hz
    obtain ⟨p,l,hp,hl⟩ := point_trial hz e
    obtain ⟨q,hq,h⟩ := mean_trial hp
    exact ⟨q,hq,(q,p,l),h,Prod.ext rfl hl.symm⟩
  have u := (convex_above cv).integral_mem (closed_above co) hh (ic.prodMk ip)
  have j : (∫ z,z ∂μ) = (∫ z,z.1 ∂μ, ∫ z,z.2 ∂μ) := integral_pair ic ip
  rw [j] at u
  obtain ⟨q,hq,⟨c,p,l⟩,hs,he⟩ := u
  change (c,p-γ*l) = (q,∫ z,z.2 ∂μ) at he
  obtain ⟨rfl,hl⟩ := Prod.mk.inj he
  exact ⟨p,l,mean_iff.mpr ⟨c,hq.trans hc,hs⟩,hl.symm⟩

/-- All three score sets coincide, before taking any supremum. -/
theorem score_sets (hd : 4 ≤ d) (e γ : ℝ) :
    attainable .mean .three e γ = rankScores (Five.game d γ) 2 e ∧
    scores γ e = rankScores (Five.game d γ) 2 e :=
  ⟨Set.Subset.antisymm (to_rank hd) ((to_scores d).trans from_scores),
    Set.Subset.antisymm (from_scores.trans (to_rank hd)) (to_scores d)⟩

/-- Paper 2, Appendix C, interpretation of the companion optimum. -/
theorem appendixC (hd : 4 ≤ d) (e γ : ℝ) :
    optimum .mean .three e γ = Phi (Five.game d γ) 2 e ∧
    sSup (scores γ e) = Phi (Five.game d γ) 2 e := by
  rw [optimum,Phi,(score_sets hd e γ).1,(score_sets hd e γ).2]
  exact ⟨rfl,rfl⟩

end
end Birrell.Decode.Att
