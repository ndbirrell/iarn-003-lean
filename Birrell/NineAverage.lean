module

public import Birrell.NinePlay

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}

theorem compact_trials (d D : ℕ) : IsCompact (trials d D NullExclusion) := by
  let X := {ρ : Fin 4 → M d d | ∀ i, Density (ρ i)}
  have cx : IsCompact X := by
    have eq : X = Set.univ.pi (fun _ : Fin 4 => {a : M d d | Density a}) := by
      ext; simp [X,Set.mem_pi]
    rw [eq]
    exact isCompact_univ_pi fun _ => compact_densities d
  let f := fun q : ((Fin 4 → M d d) × Receiver d) × Probe d D =>
    (paperCost q.2.1 q.1.1,auxError (uniform D) q.2.2.1 q.2.2.2,
      paperSuccess q.1.1 q.1.2.1 q.1.2.2.1,matchLoss q.1.1 q.1.2.2.2)
  have eq : trials d D NullExclusion = f '' ((X ×ˢ receivers d) ×ˢ probes d D) := by
    ext q
    constructor
    · rintro ⟨ρ,E,F,R,S,H,σ,a,b,c,g,rfl⟩
      exact ⟨((ρ,E,F,R),S,H,σ),⟨⟨a,b,c⟩,g⟩,rfl⟩
    · rintro ⟨⟨⟨ρ,E,F,R⟩,S,H,σ⟩,⟨⟨a,b,c⟩,g⟩,rfl⟩
      exact ⟨ρ,E,F,R,S,H,σ,a,b,c,g,rfl⟩
  rw [eq]
  apply ((cx.prod (receivers_compact d)).prod (compact_probes d D)).image
  have hc (j : Fin 3) (i : Fin 4) :
      Continuous (fun q : ((Fin 4 → M d d) × Receiver d) × Probe d D =>
        correctEffect q.1.2.1 q.1.2.2.1 j i) := by
    fin_cases j <;> fin_cases i <;> simp [correctEffect] <;> fun_prop
  unfold f paperSuccess matchLoss paperCost auxError
  fun_prop (disch := exact hc _ _)

theorem raw_inclusion (d D : ℕ) :
    trials d D Simulated ⊆ convexHull ℝ (trials d D NullExclusion) := by
  rintro _ ⟨ρ,E,F,R,S,H,σ,a,b,c,g,rfl⟩
  obtain ⟨q,Y,n,s,h,e⟩ := c.presample
  let f := fun i =>
    (paperCost S ρ,auxError (uniform D) H σ,paperSuccess ρ E F,matchLoss ρ (Y i))
  have r i : f i ∈ trials d D NullExclusion := ⟨ρ,E,F,Y i,S,H,σ,a,b,h i,g,rfl⟩
  have z : ∑ i, q i • f i =
      (paperCost S ρ,auxError (uniform D) H σ,paperSuccess ρ E F,matchLoss ρ R) := by
    rw [e ρ]
    simp [Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,f,← Finset.sum_mul,s]
  rw [← z]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => n i) s
    (fun i _ => subset_convexHull ℝ _ (r i))

open MeasureTheory

/-- Arbitrary shared-seed laws, including stochastic relabeling of the
three internal outcomes, are covered by the joint four-rate set. -/
theorem average {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m v p L : Ω → ℝ} (hm : Integrable m μ) (hv : Integrable v μ)
    (hp : Integrable p μ) (hL : Integrable L μ)
    (r : ∀ᵐ i ∂μ, (m i,v i,p i,L i) ∈ trials d D Simulated) :
    Play d D (∫ i, m i ∂μ) (∫ i, v i ∂μ) (∫ i, p i ∂μ) (∫ i, L i ∂μ) := by
  unfold Play
  rw [← integral_pair hp hL,← integral_pair hv (hp.prodMk hL),
    ← integral_pair hm (hv.prodMk (hp.prodMk hL))]
  exact (convex_convexHull ℝ _).integral_mem (compact_hull (compact_trials d D)).isClosed
    (r.mono fun _ h => raw_inclusion d D h) (hm.prodMk (hv.prodMk (hp.prodMk hL)))

end
end Birrell.Nine
