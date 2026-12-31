module

public import Birrell.EqualityRigidity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Theorem 3 with shared randomness. Equality is pointwise off a null set.
The distinguished letter and the witnessing unitary may depend on the
seed. No measurable selection of these witnesses is required. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix MeasureTheory Filter
noncomputable section

variable {Ω : Type} {ρ : Ω → Fin 4 → M 3 3} {E F : Ω → Fin 3 → M 3 3}

/-- Finite version, with no condition imposed on the strategy by equality
at seeds of zero probability. -/
theorem theorem3_finite_equality [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1)
    (hρ : ∀ x i, Density (ρ x i)) (he : ∀ x j, BinaryEffects (E x j) (F x j)) :
    (∑ x, w x * paperSuccess (ρ x) (E x) (F x)) = 7/8 ↔
      ∀ x, 0 < w x → StandardStrategy (ρ x) (E x) (F x) := by
  have ub (x : Ω) : paperSuccess (ρ x) (E x) (F x) ≤ 7/8 :=
    theorem3_upper (fun i => (hρ x i).1) (fun i => (hρ x i).2)
      (fun j => (he x j).1) (fun j => (he x j).2.1) (fun j => (he x j).2.2)
  have z : (∑ x, w x * paperSuccess (ρ x) (E x) (F x)) = 7/8 ↔
      (∑ x, w x * (7/8 - paperSuccess (ρ x) (E x) (F x))) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ht,one_mul,sub_eq_zero]
    exact eq_comm
  rw [z, Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
    mul_nonneg (hw x) (sub_nonneg.mpr (ub x)))]
  constructor
  · intro hz x hx
    have a := (mul_eq_zero.mp (hz x (Finset.mem_univ _))).resolve_left hx.ne'
    exact (theorem3_equality (hρ x) (he x)).mp (sub_eq_zero.mp a).symm
  · intro h x _
    rcases (hw x).eq_or_lt with b|b
    · rw [← b,zero_mul]
    · rw [(theorem3_equality (hρ x) (he x)).mpr (h x b),sub_self,mul_zero]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A probability average can saturate a pointwise upper bound only
when that bound is attained almost everywhere. The nonzero equality
itself ensures integrability in Lean's totalised integral convention. -/
theorem qutrit_average_eq_iff {p : Ω → ℝ} (h : ∀ᵐ x ∂μ, p x ≤ 7/8) :
    (∫ x, p x ∂μ) = 7/8 ↔ ∀ᵐ x ∂μ, p x = 7/8 := by
  have c : (∫ _ : Ω, (7/8 : ℝ) ∂μ) = 7/8 := by simp
  constructor
  · intro eq
    have hi : Integrable p μ := Integrable.of_integral_ne_zero (by rw [eq]; norm_num)
    exact (integral_eq_iff_of_ae_le hi (integrable_const (7/8 : ℝ)) h).mp (eq.trans c.symm)
  · intro g
    exact (integral_congr_ae (g : p =ᵐ[μ] fun _ => (7/8 : ℝ))).trans c

/-- Shared randomness preserves the upper bound. Here the mean score
is the ordinary expectation of an integrable random variable. -/
theorem theorem3_average
    (hρ : ∀ᵐ x ∂μ, ∀ i, Density (ρ x i))
    (he : ∀ᵐ x ∂μ, ∀ j, BinaryEffects (E x j) (F x j))
    (hi : Integrable (fun x => paperSuccess (ρ x) (E x) (F x)) μ) :
    (∫ x, paperSuccess (ρ x) (E x) (F x) ∂μ) ≤ 7/8 := by
  have bound : ∀ᵐ x ∂μ, paperSuccess (ρ x) (E x) (F x) ≤ 7/8 := by
    filter_upwards [hρ,he] with x h g
    exact theorem3_upper (fun i => (h i).1) (fun i => (h i).2)
      (fun j => (g j).1) (fun j => (g j).2.1) (fun j => (g j).2.2)
  simpa using integral_mono_ae hi (integrable_const (7/8 : ℝ)) bound

/-- The exact equality condition for a general probability law on the
shared seed. State and effect validity need hold only almost surely. -/
theorem theorem3_ae
    (hρ : ∀ᵐ x ∂μ, ∀ i, Density (ρ x i))
    (he : ∀ᵐ x ∂μ, ∀ j, BinaryEffects (E x j) (F x j)) :
    (∫ x, paperSuccess (ρ x) (E x) (F x) ∂μ) = 7/8 ↔
      ∀ᵐ x ∂μ, StandardStrategy (ρ x) (E x) (F x) := by
  have bound : ∀ᵐ x ∂μ, paperSuccess (ρ x) (E x) (F x) ≤ 7/8 := by
    filter_upwards [hρ,he] with x h g
    exact theorem3_upper (fun i => (h i).1) (fun i => (h i).2)
      (fun j => (g j).1) (fun j => (g j).2.1) (fun j => (g j).2.2)
  rw [qutrit_average_eq_iff (p := fun x => paperSuccess (ρ x) (E x) (F x)) bound]
  constructor
  · intro a
    filter_upwards [hρ,he,a] with x h g e
    exact (theorem3_equality h g).mp e
  · intro a
    filter_upwards [hρ,he,a] with x h g e
    exact (theorem3_equality h g).mpr e

/-- Almost surely the axis label is unique and the binary effects are
the only optimal effects for those same labelled preparations. -/
theorem theorem3_unique_ae
    (hρ : ∀ᵐ x ∂μ, ∀ i, Density (ρ x i))
    (he : ∀ᵐ x ∂μ, ∀ j, BinaryEffects (E x j) (F x j))
    (eq : (∫ x, paperSuccess (ρ x) (E x) (F x) ∂μ) = 7/8) :
    ∀ᵐ x ∂μ, (∀ i, RayProjector (ρ x i)) ∧ (∃! k, AxisLetter (ρ x) k) ∧
      ∀ G H : Fin 3 → M 3 3, (∀ j, BinaryEffects (G j) (H j)) →
        paperSuccess (ρ x) G H = 7/8 → E x = G ∧ F x = H := by
  filter_upwards [hρ,he,(theorem3_ae hρ he).mp eq] with x h g e
  obtain ⟨pure,axis,_,_,unique⟩ := theorem3_rigidity h g ((theorem3_equality h g).mpr e)
  exact ⟨pure,axis,unique⟩

/-- Two decoders that both attain 7/8 on average for the same seeded
preparations coincide almost everywhere, for both outcomes. -/
theorem optimal_decoders_ae {G H : Ω → Fin 3 → M 3 3}
    (hρ : ∀ᵐ x ∂μ, ∀ i, Density (ρ x i))
    (he : ∀ᵐ x ∂μ, ∀ j, BinaryEffects (E x j) (F x j))
    (hg : ∀ᵐ x ∂μ, ∀ j, BinaryEffects (G x j) (H x j))
    (eq : (∫ x, paperSuccess (ρ x) (E x) (F x) ∂μ) = 7/8)
    (eq' : (∫ x, paperSuccess (ρ x) (G x) (H x) ∂μ) = 7/8) :
    ∀ᵐ x ∂μ, E x = G x ∧ F x = H x := by
  filter_upwards [hρ,hg,theorem3_unique_ae hρ he eq,(theorem3_ae hρ hg).mp eq']
    with x h g u t
  exact u.2.2 _ _ g ((theorem3_equality h g).mpr t)

end
end Birrell
