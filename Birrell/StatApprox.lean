module

public import Birrell.StatLayers

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory Filter
noncomputable section

variable {ι : Type} [Fintype ι] {w z : ι → ℝ} {s Δ c : ℝ}

def cdf (w z : ι → ℝ) (x : ℝ) := ∑ i, if z i ≤ x then w i else 0

/-- Explicit input to the refined bounds. For Berry--Esseen use Φ
equal to the standard normal cdf, c the centre of the sum and s its
standard deviation. The approximation is *not* an axiom of the project. -/
structure CdfApprox (w z : ι → ℝ) (Φ : ℝ → ℝ) (c s Δ : ℝ) : Prop where
  scale : 0 < s
  error : 0 ≤ Δ
  density : ∀ x y, x ≤ y → Φ y - Φ x ≤ (y-x) / Real.sqrt (2*Real.pi)
  uniform : ∀ x, |cdf w z x - Φ ((x-c)/s)| ≤ Δ

theorem CdfApprox.intervals {Φ : ℝ → ℝ} (h : CdfApprox w z Φ c s Δ)
    (nw : ∀ i, 0 ≤ w i) : IntervalBound w z (1/(s * Real.sqrt (2*Real.pi))) (2*Δ) := by
  intro a b hab
  let ρ := 1/(s * Real.sqrt (2*Real.pi))
  have hs := h.scale
  have pos : 0 < ρ := by unfold ρ; positivity
  have step (x : ℝ) (hx : x < a) :
      (∑ i, if z i ∈ Set.Icc a b then w i else 0) ≤ ρ*(b-x)+2*Δ := by
    have q : (∑ i, if z i ∈ Set.Icc a b then w i else 0) ≤ cdf w z b - cdf w z x := by
      rw [cdf,cdf,← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Set.mem_Icc]
      split_ifs <;> linarith [nw i]
    have u := (abs_le.mp (h.uniform b)).2
    have l := (abs_le.mp (h.uniform x)).1
    have f := h.density ((x-c)/s) ((b-c)/s)
      (div_le_div_of_nonneg_right (sub_le_sub_right (hx.le.trans hab) _) hs.le)
    rw [show ((b-c)/s - (x-c)/s) / Real.sqrt (2*Real.pi) = ρ*(b-x) by
      unfold ρ; ring] at f
    linarith only [q,u,l,f]
  apply le_of_forall_pos_le_add
  intro ε he
  have e := step (a-ε/ρ) (sub_lt_self _ (div_pos he pos))
  change _ ≤ ρ*(b-a)+2*Δ+ε
  refine e.trans (le_of_eq ?_)
  field_simp
  ring

/-- Integrating over superlevel intervals costs only one interval
error even for a law with atoms. -/
theorem CdfApprox.average [Nonempty ι] {Φ : ℝ → ℝ} (h : CdfApprox w z Φ c s Δ)
    (nw : ∀ i, 0 ≤ w i) {f : ℝ → ℝ} {area : ℝ}
    (hi : ∀ a b, IntervalIntegrable f volume a b)
    (fr : ∀ y, f y ∈ Set.Icc (0:ℝ) 1)
    (shape : ∀ a b y, a ≤ y → y ≤ b → min (f a) (f b) ≤ f y)
    (ha : ∀ a b, a ≤ b → (∫ y in a..b, f y) ≤ area) :
    ∑ i, w i * f (z i) ≤ area/(s * Real.sqrt (2*Real.pi)) + 2*Δ := by
  have hs := h.scale
  have hd := h.error
  have q := area_bound nw (by positivity) (by positivity) (h.intervals nw) hi fr shape ha
  rwa [one_div,inv_mul_eq_div] at q

end
end Birrell.Stat
