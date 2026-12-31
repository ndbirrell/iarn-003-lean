module

public import Birrell.MonitorBase

/-! From arbitrary finite games to compact sets of mean state and score. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}

/-- A component records the average density operator and the scalar game
score. The monitor is independent of the allowed game measurements. -/
structure Game (d : ℕ) where
  plays : Set (M d d × ℝ)
  compact : IsCompact plays
  density : ∀ z ∈ plays, Density z.1
  free : ∀ ρ : M d d, Density ρ → ∃ p, (ρ,p) ∈ plays

theorem compact_densities (d : ℕ) : IsCompact {ρ : M d d | Density ρ} := by
  have hc : IsClosed {ρ : M d d | Density ρ} := by
    have h : IsClosed {ρ : M d d | ρ.PosSemidef} := by
      simp only [← Matrix.nonneg_iff_posSemidef]
      exact isClosed_le continuous_const continuous_id
    exact h.inter (isClosed_eq continuous_id.matrix_trace continuous_const)
  apply (isCompact_closedBall (0 : M d d) 1).of_isClosed_subset hc
  intro ρ h
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (positive_trace_bound h.1).trans_eq (by rw [h.2,Complex.one_re])

variable {I A J : Type} [Fintype I]
def gameMean (p : I → ℝ) (ρ : I → M d d) : M d d := ∑ i, (p i : ℂ) • ρ i

theorem gameMean_density {p : I → ℝ} (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {ρ : I → M d d} (h : ∀ i, Density (ρ i)) : Density (gameMean p ρ) := by
  constructor
  · apply Matrix.nonneg_iff_posSemidef.mp
    exact Finset.sum_nonneg fun i _ => ((h i).1.smul (Complex.zero_le_real.mpr (hn i))).nonneg
  · simp [gameMean,trace_sum,trace_smul,fun i => (h i).2,← Complex.ofReal_sum,hs]

theorem gameMean_const {p : I → ℝ} (hs : ∑ i, p i = 1) (ρ : M d d) :
    gameMean p (fun _ => ρ) = ρ := by
  rw [gameMean,← Finset.sum_smul,← Complex.ofReal_sum,hs,Complex.ofReal_one,one_smul]

/-- W may parametrise any compact nonempty collection of allowed
receivers. Continuous scores suffice, in particular every linear score. -/
def continuousGame {W : Type} [TopologicalSpace W] {p : I → ℝ}
    (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {R : Set W}
    (hc : IsCompact R) (he : R.Nonempty)
    (f : (I → M d d) × W → ℝ) (hf : Continuous f) : Game d where
  plays := (fun z => (gameMean p z.1,f z)) ''
    ({ρ : I → M d d | ∀ i, Density (ρ i)} ×ˢ R)
  compact := by
    have c : IsCompact {ρ : I → M d d | ∀ i, Density (ρ i)} :=
      by
        have eq : {ρ : I → M d d | ∀ i, Density (ρ i)} =
            Set.univ.pi (fun _ : I => {a : M d d | Density a}) := by
          ext; simp [Set.mem_pi]
        rw [eq]
        exact isCompact_univ_pi fun _ => compact_densities d
    apply (c.prod hc).image
    unfold gameMean
    exact Continuous.prodMk (by fun_prop) hf
  density := by
    rintro _ ⟨z,hz,rfl⟩
    exact gameMean_density hn hs hz.1
  free := by
    intro ρ hρ
    obtain ⟨w,hw⟩ := he
    exact ⟨_,((fun _ => ρ),w),⟨fun _ => hρ,hw⟩,Prod.ext (gameMean_const hs _) rfl⟩

variable [Fintype A] [Fintype J]

/-- The Born probabilities of a finite prepare-and-measure game, scored
by arbitrary real coefficients indexed by input, setting and output. -/
def linearScore (c : I → J → A → ℝ)
    (z : (I → M d d) × (J → A → M d d)) : ℝ :=
  ∑ i, ∑ j, ∑ a, c i j a * (z.2 j a * z.1 i).trace.re

def finiteGame {p : I → ℝ} (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {R : Set (J → A → M d d)} (hc : IsCompact R) (he : R.Nonempty)
    (c : I → J → A → ℝ) : Game d :=
  continuousGame hn hs hc he (linearScore c) (by unfold linearScore; fun_prop)

theorem finiteGame_plays {p : I → ℝ} (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {R : Set (J → A → M d d)} (hc : IsCompact R) (he : R.Nonempty)
    (c : I → J → A → ℝ) (z : M d d × ℝ) :
    z ∈ (finiteGame hn hs hc he c).plays ↔
      ∃ (ρ : I → M d d) (E : J → A → M d d), (∀ i, Density (ρ i)) ∧ E ∈ R ∧
        (gameMean p ρ,linearScore c (ρ,E)) = z := by
  constructor
  · rintro ⟨⟨ρ,E⟩,⟨hr,he'⟩,hz⟩
    exact ⟨ρ,E,hr,he',hz⟩
  · rintro ⟨ρ,E,hr,he',hz⟩
    exact ⟨(ρ,E),⟨hr,he'⟩,hz⟩

end
end Birrell.Monitor
