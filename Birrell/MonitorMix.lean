module

public import Birrell.MonitorDomain

/-! Group by rank and preserve both budgets simultaneously, including zero weights. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}

def weights (n : ℕ) : Set (Fin n → ℝ) :=
  {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}

theorem compact_weights (n : ℕ) : IsCompact (weights n) := by
  have h : IsClosed {w : Fin n → ℝ | ∀ j, 0 ≤ w j} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have hc : IsClosed (weights n) :=
    h.inter (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  apply (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset hc
  intro w hw
  exact ⟨hw.1,fun i => (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hw.2⟩

def tag (π : Fin D → ℝ) (t : Fin (D+1)) (y : ℝ × ℝ) : Record := (y.1,missed π t,y.2)

def rankChoice (G : Game d) (D : ℕ) :=
  {y : Fin (D+1) → ℝ × ℝ | ∀ t, y t ∈ rankPairs G (d-D+t.val)}

def combine (π : Fin D → ℝ) (w : Fin (D+1) → ℝ) (y : Fin (D+1) → ℝ × ℝ) : Record :=
  ∑ t, w t • tag π t (y t)

def grouped (G : Game d) (π : Fin D → ℝ) : Set Record :=
  {z | ∃ w ∈ weights (D+1), ∃ y ∈ rankChoice G D, combine π w y = z}

theorem combine_eq (π : Fin D → ℝ) (w : Fin (D+1) → ℝ) (y : Fin (D+1) → ℝ × ℝ) :
    combine π w y = (∑ t, w t * (y t).1,∑ t, w t * missed π t,∑ t, w t * (y t).2) := by
  simp [combine,tag,Prod.fst_sum,Prod.snd_sum,Prod.ext_iff]

variable {G : Game d} {π : Fin D → ℝ}

/-- The pass-projector construction extends to all game-only shared mixtures. -/
theorem tag_mem (hd : D < d) (hp : Prior π) (t : Fin (D+1))
    {y : ℝ × ℝ} (hy : y ∈ rankPairs G (d-D+t.val)) :
    tag π t y ∈ observed G π := by
  have sub : singleRank G (d-D+t.val) ⊆ {u | tag π t u ∈ observed G π} := by
    rintro _ ⟨⟨z,P⟩,⟨hz,hP⟩,rfl⟩
    obtain ⟨F,σ,hf,he,_⟩ := pass_projector hd hp hP.1 hP.2
    apply subset_convexHull ℝ (singleTrial G π)
    exact ⟨(z,(P,F,σ)),⟨hz,hf⟩,by simp [tag,he]⟩
  have conv : Convex ℝ {u | tag π t u ∈ observed G π} := by
    intro a ha b hb u v hu hv ht
    have e : tag π t (u • a + v • b) = u • tag π t a + v • tag π t b := by
      simp [tag,← add_mul,ht]
    change tag π t (u • a + v • b) ∈ observed G π
    rw [e]
    exact (convex_convexHull ℝ (singleTrial G π)) ha hb hu hv ht
  exact convexHull_min sub conv hy

theorem grouped_feasible (hd : D < d) (hp : Prior π) :
    grouped G π ⊆ observed G π := by
  rintro _ ⟨w,hw,y,hy,rfl⟩
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2
    (fun i _ => tag_mem hd hp i (hy i))

/-- Reweight within a rank. When the new rank has zero probability,
either old component may be kept. -/
private theorem merge_rank {K : Set (ℝ × ℝ)} (hc : Convex ℝ K) {x y : ℝ × ℝ}
    (hx : x ∈ K) (hy : y ∈ K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (π : Fin D → ℝ) (t : Fin (D+1)) :
    ∃ z ∈ K, (a+b) • tag π t z = a • tag π t x + b • tag π t y := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have a0 : a = 0 := by linarith
    have b0 : b = 0 := by linarith
    exact ⟨x,hx,by simp [a0,b0]⟩
  have he : a/(a+b) + b/(a+b) = 1 := by rw [← add_div,div_self h.ne']
  refine ⟨_,hc hx hy (div_nonneg ha h.le) (div_nonneg hb h.le) he,?_⟩
  ext <;> simp [tag] <;> field_simp

theorem grouped_convex (G : Game d) (π : Fin D → ℝ) : Convex ℝ (grouped G π) := by
  rintro _ ⟨w,hw,x,hx,rfl⟩ _ ⟨u,hu,y,hy,rfl⟩ a b ha hb ht
  let v := fun t => a*w t+b*u t
  have hv : v ∈ weights (D+1) := by
    refine ⟨fun t => add_nonneg (mul_nonneg ha (hw.1 t)) (mul_nonneg hb (hu.1 t)),?_⟩
    simp only [v, Finset.sum_add_distrib,← Finset.mul_sum,hw.2,hu.2,mul_one,ht]
  choose z hz he using fun t => merge_rank (convex_convexHull ℝ _) (hx t) (hy t)
    (mul_nonneg ha (hw.1 t)) (mul_nonneg hb (hu.1 t)) π t
  refine ⟨v,hv,z,hz,?_⟩
  simp only [combine,v,he,Finset.sum_add_distrib,Finset.smul_sum,mul_smul]

/-- Allow either error budget to have slack while preserving the score. -/
def relax (K : Set Record) : Set Record :=
  {z | ∃ y ∈ K, y.1 ≤ z.1 ∧ y.2.1 ≤ z.2.1 ∧ y.2.2 = z.2.2}

theorem relax_convex {K : Set Record} (h : Convex ℝ K) : Convex ℝ (relax K) := by
  rintro x ⟨u,hu,h₁,h₂,h₃⟩ y ⟨v,hv,k₁,k₂,k₃⟩ a b ha hb ht
  refine ⟨_,h hu hv ha hb ht,?_,?_,?_⟩ <;> simp [h₃,k₃] <;> gcongr

theorem trial_to_grouped (hd : D < d) (hp : Prior π) :
    singleTrial G π ⊆ relax (grouped G π) := by
  rintro _ ⟨⟨z,⟨S,F,σ⟩⟩,⟨hz,h⟩,rfl⟩
  obtain ⟨w,P,hw,ht,hP,hm,hv⟩ := reduce_detector hd hp h (G.density _ hz)
  let y := fun t => (projectorCost (P t) z.1,z.2)
  have hy : y ∈ rankChoice G D := fun t =>
    subset_convexHull ℝ _ ⟨(z,P t),⟨hz,hP t⟩,rfl⟩
  refine ⟨combine π w y,⟨w,⟨hw,ht⟩,y,hy,rfl⟩,?_⟩
  rw [combine_eq]
  exact ⟨hm,hv,by simp [y,← Finset.sum_mul,ht]⟩

/-- Both directions of the monitor reduction before maximising the score. -/
theorem component_reduction (hd : D < d) (hp : Prior π) (G : Game d) :
    observed G π ⊆ relax (grouped G π) ∧ grouped G π ⊆ observed G π :=
  ⟨convexHull_min (trial_to_grouped hd hp) (relax_convex (grouped_convex G π)),
    grouped_feasible hd hp⟩

end
end Birrell.Monitor
