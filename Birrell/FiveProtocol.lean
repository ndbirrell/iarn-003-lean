module

public import Birrell.FiveSampling
public import Birrell.FiveTheorem

@[expose] public section
set_option autoImplicit false
namespace Birrell.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D k : ℕ} {γ : ℝ} {π : Fin D → ℝ}

/-- A game-only component using the original three-outcome measurement
with classical postprocessing. -/
def rawRank (d : ℕ) (γ : ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  {z | ∃ (ρ : Fin 4 → M d d) (P : M d d) (E F : Fin 3 → M d d) (L : Fin 4 → M d d),
    (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = k ∧
    (∀ j, BinaryEffects (E j) (F j)) ∧ Simulated L ∧
    z = (paperCost P ρ,paperSuccess ρ E F - γ*matchLoss ρ L)}

/-- A monitored strategy before presampling. The pass effect S and
identification effects A belong to the same monitor. -/
def rawTrial (d : ℕ) (γ : ℝ) (π : Fin D → ℝ) : Set Monitor.Record :=
  {z | ∃ (ρ : Fin 4 → M d d) (E F : Fin 3 → M d d) (L : Fin 4 → M d d)
    (S : M d d) (A σ : Fin D → M d d),
    (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧ Simulated L ∧
    Detector S A σ ∧
    z = (paperCost S ρ,auxError π A σ,paperSuccess ρ E F - γ*matchLoss ρ L)}

theorem trial_iff {z : Monitor.Record} :
    z ∈ singleTrial (game d γ) π ↔
    ∃ (ρ : Fin 4 → M d d) (E F : Fin 3 → M d d) (L : Fin 4 → M d d)
      (S : M d d) (A σ : Fin D → M d d),
      (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧ NullExclusion L ∧
      Detector S A σ ∧
      z = (paperCost S ρ,auxError π A σ,paperSuccess ρ E F - γ*matchLoss ρ L) := by
  constructor
  · rintro ⟨⟨w,S,A,σ⟩,⟨hw,hd⟩,rfl⟩
    obtain ⟨ρ,E,F,L,hρ,he,hl,rfl⟩ := plays_iff.mp hw
    exact ⟨ρ,E,F,L,S,A,σ,hρ,he,hl,hd,Prod.ext (cost_of_mean ρ S) rfl⟩
  · rintro ⟨ρ,E,F,L,S,A,σ,hρ,he,hl,hd,rfl⟩
    refine ⟨(((1/4:ℂ) • ∑ i, ρ i,paperSuccess ρ E F - γ*matchLoss ρ L),S,A,σ),
      ⟨plays_iff.mpr ⟨ρ,E,F,L,hρ,he,hl,rfl⟩,hd⟩,?_⟩
    exact Prod.ext (cost_of_mean ρ S) rfl

private theorem score_average {p : Assignment → ℝ} (hs : ∑ x, p x = 1)
    (s γ : ℝ) (r : Assignment → ℝ) :
    (∑ x, p x * (s - γ*r x)) = s - γ*∑ x, p x*r x := by
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul]
  rw [Finset.mul_sum]
  exact congrArg (s - ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

/-- Exact correspondence for each rank, at the same ambient dimension. -/
theorem raw_rank_eq (d : ℕ) (γ : ℝ) (k : ℕ) :
    convexHull ℝ (rawRank d γ k) = rankPairs (game d γ) k := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨ρ,P,E,F,L,hρ,hp,hr,he,hl,rfl⟩
    obtain ⟨p,R,hp0,hp1,hn,hs⟩ := hl.presample
    let y := fun x => (paperCost P ρ,paperSuccess ρ E F - γ*matchLoss ρ (R x))
    have h (x) : y x ∈ singleRank (game d γ) k :=
      singleRank_iff.mpr ⟨ρ,P,E,F,R x,hρ,hp,hr,he,hn x,rfl⟩
    have t : (∑ x, p x • y x) =
        (paperCost P ρ,paperSuccess ρ E F - γ*matchLoss ρ L) := by
      rw [hs ρ]
      simp [Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,y,← Finset.sum_mul,hp1,
        score_average hp1]
    rw [← t]
    exact (convex_convexHull ℝ _).sum_mem (fun x _ => hp0 x) hp1
      (fun x _ => subset_convexHull ℝ _ (h x))
  · apply convexHull_mono
    intro z hz
    obtain ⟨ρ,P,E,F,L,hρ,hp,hr,he,hl,e⟩ := singleRank_iff.mp hz
    exact ⟨ρ,P,E,F,L,hρ,hp,hr,he,simulated_of_null hl,e⟩

/-- Presampling preserves the complete triple of rates, including the
joint feasible set used for the minimum auxiliary coefficient. -/
theorem raw_observed_eq (d : ℕ) (γ : ℝ) (π : Fin D → ℝ) :
    convexHull ℝ (rawTrial d γ π) = observed (game d γ) π := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨ρ,E,F,L,S,A,σ,hρ,he,hl,hd,rfl⟩
    obtain ⟨p,R,hp0,hp1,hn,hs⟩ := hl.presample
    let y := fun x =>
      (paperCost S ρ,auxError π A σ,paperSuccess ρ E F - γ*matchLoss ρ (R x))
    have h (x) : y x ∈ singleTrial (game d γ) π :=
      trial_iff.mpr ⟨ρ,E,F,R x,S,A,σ,hρ,he,hn x,hd,rfl⟩
    have t : (∑ x, p x • y x) =
        (paperCost S ρ,auxError π A σ,paperSuccess ρ E F - γ*matchLoss ρ L) := by
      rw [hs ρ]
      simp [Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,y,← Finset.sum_mul,hp1,
        score_average hp1]
    rw [← t]
    exact (convex_convexHull ℝ _).sum_mem (fun x _ => hp0 x) hp1
      (fun x _ => subset_convexHull ℝ _ (h x))
  · apply convexHull_mono
    intro z hz
    obtain ⟨ρ,E,F,L,S,A,σ,hρ,he,hl,hd,e⟩ := trial_iff.mp hz
    exact ⟨ρ,E,F,L,S,A,σ,hρ,he,simulated_of_null hl,hd,e⟩

end
end Birrell.Five
