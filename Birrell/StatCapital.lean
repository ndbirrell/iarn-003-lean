module

public import Birrell.StatSample
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory Filter
noncomputable section
variable {n : ℕ} {P : Plan n}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]


/-- The start with index t occurs between records t and t+1. -/
def factor (P : Plan n) (J : ℕ → Ω → Branch n) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :=
  P.G (J t ω) (X t ω)

def wealth (F : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) := ∏ s ∈ Finset.range t, F s ω

variable {J : ℕ → Ω → Branch n} {X : ℕ → Ω → ℝ}
    {u : ℕ → Branch n → Ω → ℝ} {ℱ : Filtration ℕ mΩ}

theorem factor_decreasing (v : P.Valid) (j : Branch n) : StrictAnti (P.G j) := by
  intro x y h
  have := mul_pos (mul_pos v.2.2.2.1 (div_pos (v.2.2.1 j) (v.1 j))) (sub_pos.mpr h)
  unfold Plan.G
  linarith

theorem factor_bounds (v : P.Valid) :
    ∃ C : ℝ, ∀ j : Branch n, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 < P.G j x ∧ P.G j x ≤ C := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun j => P.G j 0) Finset.univ_nonempty
  exact ⟨P.G k 0,fun j x hx => ⟨lt_of_lt_of_le (v.2.2.2.2 j)
    ((factor_decreasing v j).antitone hx.2),
    ((factor_decreasing v j).antitone hx.1).trans (hk j (Finset.mem_univ _))⟩⟩

/-- Adaptation expresses that the factor is known when its record is
complete. No independence between starts is required. -/
structure Protocol (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (P : Plan n)
    (J : ℕ → Ω → Branch n) (X : ℕ → Ω → ℝ) (u : ℕ → Branch n → Ω → ℝ) : Prop where
  valid : P.Valid
  recorded : ∀ t, StronglyMeasurable[ℱ (t+1)] (factor P J X t)
  bounded : ∀ t ω, X t ω ∈ Set.Icc (0:ℝ) 1
  sample : ∀ t, Sample μ (ℱ t) P (J t) (X t) (u t)
  null : ∀ t, ∀ᵐ ω ∂μ, P.threshold ≤ ∑ j, P.weight j * u t j ω

omit mΩ in
theorem wealth_step (F : ℕ → Ω → ℝ) (t : ℕ) :
    wealth F (t+1) = wealth F t * F t := by
  funext ω
  exact Finset.prod_range_succ _ _

omit [IsProbabilityMeasure μ] in
theorem Protocol.positive (h : Protocol μ ℱ P J X u) (t : ℕ) (ω : Ω) :
    0 < wealth (factor P J X) t ω := by
  obtain ⟨C,b⟩ := factor_bounds h.valid
  exact Finset.prod_pos fun i _ => (b _ _ (h.bounded i ω)).1

omit [IsProbabilityMeasure μ] in
theorem Protocol.adapted (h : Protocol μ ℱ P J X u) :
    StronglyAdapted ℱ (wealth (factor P J X)) := by
  intro t
  induction t with
  | zero => rw [show wealth (factor P J X) 0 = fun _ => 1 by funext; simp [wealth]]
            exact stronglyMeasurable_const
  | succ t ih =>
    rw [wealth_step]
    exact (ih.mono (ℱ.mono (Nat.le_succ _))).mul (h.recorded t)

theorem Protocol.integrable (h : Protocol μ ℱ P J X u) (t : ℕ) :
    Integrable (wealth (factor P J X) t) μ := by
  obtain ⟨C,b⟩ := factor_bounds h.valid
  apply (integrable_const (μ:=μ) (C^t)).mono'
    ((h.adapted t).mono (ℱ.le t)).aestronglyMeasurable
  apply Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs, abs_of_pos (h.positive t ω)]
  have r : wealth (factor P J X) t ω ≤ ∏ _i ∈ Finset.range t, C :=
    Finset.prod_le_prod₀ (fun i _ => (b _ _ (h.bounded i ω)).1.le)
      (fun i _ => (b _ _ (h.bounded i ω)).2)
  simpa using r

theorem Protocol.supermartingale (h : Protocol μ ℱ P J X u) :
    Supermartingale (wealth (factor P J X)) ℱ μ := by
  refine supermartingale_nat h.adapted h.integrable ?_
  intro t
  have i := h.integrable (t+1)
  rw [wealth_step] at i ⊢
  have j : Integrable (factor P J X t) μ := by
    obtain ⟨C,b⟩ := factor_bounds h.valid
    refine (integrable_const (μ:=μ) C).mono'
      ((h.recorded t).mono (ℱ.le _)).aestronglyMeasurable (Eventually.of_forall ?_)
    intro ω
    have p := b (J t ω) _ (h.bounded t ω)
    rw [factor,Real.norm_eq_abs,abs_of_pos p.1]
    exact p.2
  have q : μ[factor P J X t | ℱ t] ≤ᵐ[μ] fun _ => 1 :=
    (h.sample t).factor_le_one h.valid (ℱ.le _) (h.null t)
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (h.adapted t) i j,q] with ω r s
  rw [r,Pi.mul_apply]
  exact mul_le_of_le_one_right (h.positive t ω).le s

end
end Birrell.Stat
