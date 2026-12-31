module

public import Birrell.CalResults

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory Filter
noncomputable section
variable {n : ℕ} {P : Plan n}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℋ : MeasurableSpace Ω}

abbrev Branch (n : ℕ) := Fin (n+1)

def tag (J : Ω → Branch n) (j : Branch n) (ω : Ω) : ℝ := if J ω = j then 1 else 0

/-- Conditional probabilities and joint first moments. Since frequencies are
positive, the second equality specifies the conditional branch means uniquely. -/
structure Sample (μ : Measure Ω) (ℋ : MeasurableSpace Ω) (P : Plan n)
    (J : Ω → Branch n) (X : Ω → ℝ) (u : Branch n → Ω → ℝ) : Prop where
  itag : ∀ j, Integrable (tag J j) μ
  iloss : ∀ j, Integrable (tag J j * X) μ
  prob : ∀ j, μ[tag J j | ℋ] =ᵐ[μ] fun _ => P.freq j
  mean : ∀ j, μ[tag J j * X | ℋ] =ᵐ[μ] P.freq j • u j

variable {J : Ω → Branch n} {X : Ω → ℝ} {u : Branch n → Ω → ℝ}

/-- Forgetting a shared seed preserves the same branch probabilities in
both classes and averages the losses over that same conditional law. -/
theorem Sample.forget {ℱ : MeasurableSpace Ω} (h : Sample μ ℋ P J X u)
    (hle : ℱ ≤ ℋ) (hm : ℋ ≤ mΩ) :
    Sample μ ℱ P J X (fun j => μ[u j | ℱ]) where
  itag := h.itag
  iloss := h.iloss
  prob j := by
    refine (condExp_condExp_of_le hle hm).symm.trans ?_
    exact (condExp_congr_ae (m:=ℱ) (h.prob j)).trans (EventuallyEq.of_eq
      (condExp_const (hle.trans hm) _))
  mean j := by
    refine (condExp_condExp_of_le hle hm).symm.trans ?_
    exact (condExp_congr_ae (m:=ℱ) (h.mean j)).trans (condExp_smul _ _ _)

def charge (P : Plan n) (J : Ω → Branch n) (X : Ω → ℝ) (j : Branch n) :=
  (P.weight j / P.freq j) • (P.target j • tag J j - tag J j * X)

omit mΩ in
theorem factor_decompose (P : Plan n) (J : Ω → Branch n) (X : Ω → ℝ) :
    (fun ω => P.G (J ω) (X ω)) =
    (fun _ => (1:ℝ)) + P.stake • ((fun _ => P.margin) + ∑ j, charge P J X j) := by
  funext ω
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (J ω)]
  · simp [charge,tag,Plan.G]
  · intro j _ h
    simp [charge,tag,Ne.symm h]
  · simp

omit [IsProbabilityMeasure μ] in
theorem Sample.integrable_charge (h : Sample μ ℋ P J X u) (j : Branch n) :
    Integrable (charge P J X j) μ :=
  (((h.itag j).const_mul _).sub (h.iloss j)).const_mul _

omit [IsProbabilityMeasure μ] in
theorem Sample.charge_mean (h : Sample μ ℋ P J X u) (v : P.Valid) (j : Branch n) :
    μ[charge P J X j | ℋ] =ᵐ[μ] fun ω => P.weight j * (P.target j - u j ω) := by
  have a : Integrable (P.target j • tag J j) μ := (h.itag j).const_mul _
  unfold charge
  filter_upwards [condExp_smul (μ:=μ) (P.weight j/P.freq j)
    (P.target j • tag J j - tag J j * X) ℋ, condExp_sub a (h.iloss j) ℋ,
    condExp_smul (μ:=μ) (P.target j) (tag J j) ℋ,h.prob j,h.mean j] with ω r s t f g
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at *
  rw [r,s,t,f,g]
  field_simp [(v.1 j).ne']

theorem Sample.factor_mean (h : Sample μ ℋ P J X u) (v : P.Valid) (hm : ℋ ≤ mΩ) :
    μ[fun ω => P.G (J ω) (X ω) | ℋ] =ᵐ[μ]
      fun ω => 1 + P.stake * (P.threshold - ∑ j, P.weight j * u j ω) := by
  have ci : ∀ j ∈ Finset.univ, Integrable (charge P J X j) μ :=
    fun j _ => h.integrable_charge (mΩ:=mΩ) j
  have i := integrable_finsetSum' _ ci
  have a := (integrable_const (μ:=μ) P.margin).add i
  have b : Integrable (P.stake • ((fun _ => P.margin) + ∑ j, charge P J X j)) μ :=
    a.const_mul P.stake
  rw [factor_decompose]
  filter_upwards [condExp_add (integrable_const (μ:=μ) (1:ℝ)) b ℋ,
    condExp_smul (μ:=μ) P.stake ((fun _ => P.margin) + ∑ j, charge P J X j) ℋ,
    condExp_add (integrable_const (μ:=μ) P.margin) i ℋ,
    condExp_finsetSum ci ℋ, ae_all_iff.mpr (h.charge_mean (mΩ:=mΩ) v)] with ω x y z r t
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at *
  rw [x,y,z,r,condExp_const hm,condExp_const hm]
  simp only [t, Plan.margin,mul_sub, Finset.sum_sub_distrib]
  ring

theorem Sample.factor_le_one (h : Sample μ ℋ P J X u) (v : P.Valid) (hm : ℋ ≤ mΩ)
    (null : ∀ᵐ ω ∂μ, P.threshold ≤ ∑ j, P.weight j * u j ω) :
    μ[fun ω => P.G (J ω) (X ω) | ℋ] ≤ᵐ[μ] fun _ => 1 := by
  filter_upwards [h.factor_mean (mΩ:=mΩ) v hm,null] with ω e q
  rw [e]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos v.2.2.2.1.le (sub_nonpos.mpr q))

end
end Birrell.Stat
