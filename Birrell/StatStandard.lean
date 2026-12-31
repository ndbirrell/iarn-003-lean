module

public import Birrell.StatEnclosure

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory Filter
noncomputable section

variable {ι : Type} [Fintype ι] {r g : ι → ℝ} {N m : ℕ}
    {Φ : ℝ → ℝ} {E B a D F : ℝ}

/-- The cited approximation for the *standardised* sum under the
indicated endpoint law. Neither the shift nor positivity of the
variance is an assumption of this predicate. -/
def BerryEstimate (r g : ι → ℝ) (N : ℕ) (Φ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, |cdf (fun x : Fin N → ι => pathMass r x)
    (fun x => (logSum g x - N * meanLog r g) / logScale r g N) t - Φ t| ≤ deltaBE r g N

theorem BerryEstimate.shift (be : BerryEstimate r g N Φ) (pos : 0 < logScale r g N)
    (α : ℝ) : UniformBE r g α N Φ := by
  refine ⟨pos,fun x => ?_⟩
  have eq : cdf (fun p : Fin N → ι => pathMass r p) (gap g α) x =
      cdf (fun p : Fin N → ι => pathMass r p)
        (fun p => (logSum g p - N * meanLog r g) / logScale r g N)
        ((x - (N * meanLog r g - Real.log (1/α))) / logScale r g N) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have k : gap g α p ≤ x ↔ (logSum g p - N * meanLog r g) / logScale r g N ≤
        (x - (N * meanLog r g - Real.log (1/α))) / logScale r g N := by
      rw [div_le_div_iff_of_pos_right pos, gap]
      constructor <;> intro h <;> linarith only [h]
    simp only [k]
  rw [eq]
  exact be _

theorem RefinedCertificate.endpoint_miss [Nonempty ι]
    (c : RefinedCertificate r g N E B)
    (hr : ∀ i, 0 ≤ r i) (one : ∑ i, r i = 1) (hg : ∀ i, 0 < g i)
    (norm : NormalRef Φ) (be : BerryEstimate (tilt r g (1/2)) g N Φ) :
    miss r g (1/0.00001) N < E :=
  (endpoint_concentration hr one hg (by norm_num : (0:ℝ) < 0.00001)
    ((be.shift c.scale _).approx norm)).trans_lt c.endpoint

/-- The original law r is used for the *lower* bound. No normal
approximation for the tilted law is needed here. -/
theorem ShortCertificate.miss_lower (c : ShortCertificate r g N a D F)
    (hr : ∀ i, 0 ≤ r i) (one : ∑ i, r i = 1) (hg : ∀ i, 0 < g i)
    (norm : NormalRef Φ) (be : BerryEstimate r g N Φ) (ma : 0 ≤ a) (hm : m ≤ N) :
    0.0215963 - D - F < miss r g (1/0.00001) m :=
  (sub_le_sub (sub_le_sub_left c.delta.le _) c.recover.le).trans_lt
    (shortened hr one hg (by norm_num : (0:ℝ) < 0.00001) norm (be.shift c.scale _)
      (ma.trans c.margin.le) hm)

theorem RefinedCertificate.bounded_miss {n : ℕ} {P : Plan n} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : ℕ → Ω → Fin (n+1)} {X : ℕ → Ω → ℝ}
    (c : RefinedCertificate (endpointMass P) (endpointG P) N E B)
    (norm : NormalRef Φ)
    (be : BerryEstimate (tilt (endpointMass P) (endpointG P) (1/2)) (endpointG P) N Φ)
    (alt : PowerLaw μ P J X) :
    μ.real (survives P J X 0.00001 N) < B :=
  (alt.concentration (by norm_num : (0:ℝ) < 0.00001)
    ((be.shift c.scale _).approx norm)).trans_lt c.bounded

end
end Birrell.Stat
