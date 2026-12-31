module

public import Birrell.SixCover
public import Birrell.SixSupports

@[expose] public section
set_option autoImplicit false
namespace Birrell.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {π : Fin D → ℝ} {γ V : ℝ}

/-- Explicit piecewise-linear optimum, including the constant continuation
from the second cumulative auxiliary probability up to one. -/
theorem zero_formula (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D) (hg : 0 ≤ γ)
    (hv : V ∈ Set.Icc (0:ℝ) 1) :
    optimum (game d γ) π 0 V =
      hullValue (Phi (game d γ) 2 0) (low π hD) (nextPr π hD) V := by
  obtain ⟨p,q,_⟩ := first_pair hp hD
  have ht := (zero_plane_bounds (d := d) (by omega) hg).2
  refine le_antisymm ?_ (hull_le_cover p q (pair_le_one hp hD)
    (zero_covers dim hp hD γ) hv)
  exact hull_upper p q ht (optimum_le_one (by omega) hp hg le_rfl hv.1)
    fun _ _ hb h₂ h₃ h₄ => zero_support dim hp hD hg hv.1 hb h₂ h₃ h₄

theorem zero_least (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D) (hg : 0 ≤ γ) :
    LeastEnvelope (Phi (game d γ) 2 0) (low π hD) (nextPr π hD)
      (optimum (game d γ) π 0) := by
  obtain ⟨p,q,_⟩ := first_pair hp hD
  refine ⟨zero_covers dim hp hD γ,?_⟩
  intro f hf V hv
  rw [zero_formula dim hp hD hg hv]
  exact hull_le_cover p q (pair_le_one hp hD) hf hv

theorem zero_tail (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D) (hg : 0 ≤ γ)
    (hv : V ∈ Set.Icc (0:ℝ) 1) (h : low π hD + nextPr π hD ≤ V) :
    optimum (game d γ) π 0 V = 1 := by
  rw [zero_formula dim hp hD hg hv,hullValue,ite_eq_left h]

/-- Without the middle vertex only mixtures of the first and last
points are available. The best one spends at most V and is attained. -/
theorem skip_maximum {a p q : ℝ} (ha : a ≤ 1) (hp : 0 < p) (hq : 0 < q)
    (hv : 0 ≤ V) :
    IsGreatest {s : ℝ | ∃ t ∈ Set.Icc (0:ℝ) 1, t*(p+q) ≤ V ∧ s=blend a 1 t}
      (skipValue a p q V) := by
  have d := add_pos hp hq
  let t := min 1 (V/(p+q))
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg hv d.le),min_le_left _ _⟩
  refine ⟨⟨t,ht,(le_div_iff₀ d).mp (min_le_right _ _),rfl⟩,?_⟩
  rintro s ⟨r,hr,hc,rfl⟩
  have h : r ≤ t := le_min hr.2 ((le_div_iff₀ d).mpr hc)
  change blend a 1 r ≤ blend a 1 t
  unfold blend
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha)]

/-- Strict necessity means that deleting rank three lowers the upper
envelope at some budget. The first auxiliary probability witnesses it. -/
theorem vertex_criterion (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D) (hg : 0 ≤ γ) :
    let a := Phi (game d γ) 2 0
    let p := low π hD
    let q := nextPr π hD
    (∃ V ∈ Set.Icc (0:ℝ) 1, skipValue a p q V < optimum (game d γ) π 0 V) ↔
      (1/8)/(7/8-a) < q/p := by
  intro a p q
  obtain ⟨h₁,h₂,_⟩ := first_pair hp hD
  have ha : a < 7/8 := (zero_plane_bounds (by omega) hg).2
  rw [← rare_ratio h₁ ha]
  constructor
  · rintro ⟨V,hv,h⟩
    by_contra! flat
    rw [zero_formula dim hp hD hg hv,skip_when_flat h₁ h₂ flat] at h
    exact lt_irrefl _ h
  · intro steep
    have h : p+q ≤ 1 := pair_le_one hp hD
    have l : p ≤ 1 := (le_add_of_nonneg_right h₂.le).trans h
    refine ⟨p,⟨h₁.le,l⟩,?_⟩
    exact ((middle_above h₁ h₂).mpr steep).trans_le (zero_covers dim hp hD γ).2.2.1

theorem uniform_zero (dim : d = D+2) (hD : 2 ≤ D) (hg : 0 ≤ γ)
    (hv : V ∈ Set.Icc (0:ℝ) 1) :
    let θ := min 1 ((D:ℝ)*V/2)
    optimum (game d γ) (uniform D) 0 V =
      (1-θ)*Phi (game d γ) 2 0 + θ := by
  intro θ
  have hp : Prior (uniform D) := uniform_prior (by omega)
  obtain ⟨p,q,_⟩ := first_pair hp hD
  have l := (zero_plane_bounds (d := d) (by omega) hg).1
  have eq : nextPr (uniform D) hD = low (uniform D) hD := rfl
  have f : (7/8-Phi (game d γ) 2 0)*nextPr (uniform D) hD ≤ low (uniform D) hD/8 := by
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_right l.le p.le]
  rw [zero_formula dim hp hD hg hv,skip_when_flat p q f,skipValue,blend,mul_one]
  have n : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have e : V/(low (uniform D) hD+nextPr (uniform D) hD) = (D:ℝ)*V/2 := by
    change V/(1/(D:ℝ)+1/D) = _
    rw [← add_div]
    field_simp
    ring
  rw [e]

end
end Birrell.Six
