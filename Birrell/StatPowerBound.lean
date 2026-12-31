module
public import Birrell.StatPower
public import Birrell.StatSample
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory
noncomputable section
variable {n : ℕ} {P : Plan n}

private theorem factor_pos (v : P.Valid) (j) {x : ℝ} (hx : x ≤ 1) : 0 < P.G j x := by
  have h := mul_nonneg (mul_pos v.2.2.2.1 (div_pos (v.2.2.1 j) (v.1 j))).le
    (sub_nonneg.mpr hx)
  have b := v.2.2.2.2 j
  unfold Plan.G at *
  linarith only [h,b]

theorem endpoint_pos (v : P.Valid) (i) : 0 < endpointG P i :=
  factor_pos v _ (by split <;> norm_num)

theorem endpoint_nn (v : P.Valid) (t : ∀ j, P.target j ∈ Set.Icc (0:ℝ) 1)
    (i) : 0 ≤ endpointMass P i :=
  mul_nonneg (v.1 _).le (ite_nonneg (t _).1 (sub_nonneg.mpr (t _).2))

theorem endpoint_sum (v : P.Valid) : ∑ i, endpointMass P i = 1 := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ v.2.1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [endpointMass]
  ring

def splitLoss (j : Fin (n+1)) (x : ℝ) (i : Endpoint n) : ℝ :=
  if j = i.1 then (if i.2 then x else 1-x) else 0

theorem split_range {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (j : Fin (n+1)) (i) :
    splitLoss j x i ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨x0,x1⟩ := hx
  unfold splitLoss
  split_ifs <;> constructor <;> linarith

/-- Convexity only on the positive ray is needed. -/
def Chord (f : ℝ → ℝ) : Prop :=
  ∀ a b x : ℝ, 0 < a → 0 < b → x ∈ Set.Icc (0:ℝ) 1 →
    f (x*a + (1-x)*b) ≤ x*f a + (1-x)*f b

theorem one_chord (v : P.Valid) {f : ℝ → ℝ} (conv : Chord f)
    {s x : ℝ} (hs : 0 < s) (hx : x ∈ Set.Icc (0:ℝ) 1) (j) :
    f (s * P.G j x) ≤ ∑ i, splitLoss j x i * f (s * endpointG P i) := by
  have e : s * P.G j x = x*(s * P.G j 1)+(1-x)*(s * P.G j 0) := by unfold Plan.G; ring
  rw [e, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp only [Fintype.sum_bool,splitLoss,endpointG,ite_true,Bool.false_eq_true,ite_false]
    exact conv _ _ _ (mul_pos hs (v.2.2.2.2 _))
      (mul_pos hs (factor_pos v _ zero_le_one)) hx
  · intro i _ ne; simp [splitLoss, Ne.symm ne]
  · simp

private theorem endpoint_step (N : ℕ) (f : ℝ → ℝ) :
    (∑ x : Fin (N+1) → Endpoint n,
      pathMass (endpointMass P) x * f (∏ i, endpointG P (x i))) =
    ∑ j, endpointMass P j * ∑ x : Fin N → Endpoint n,
      pathMass (endpointMass P) x * f ((∏ i, endpointG P (x i))*endpointG P j) := by
  rw [← (Fin.consEquiv (fun _ : Fin (N+1) => Endpoint n)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [pathMass, Fin.prod_univ_succ, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero,
    Fin.cons_succ, mul_assoc]
  rw [mul_comm (endpointG P j)]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {J : ℕ → Ω → Fin (n+1)} {X : ℕ → Ω → ℝ}

def capital (P : Plan n) (J : ℕ → Ω → Fin (n+1)) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :=
  ∏ k ∈ Finset.range t, P.G (J k ω) (X k ω)

/-- Fresh sampling expressed as two conditional first moments given the
previous product. For each branch the indicators are weighted by X
and 1-X respectively. Their sum gives the branch frequency. No assumption
on the shape of an interior loss distribution is needed. -/
structure PowerLaw (μ : Measure Ω) (P : Plan n) (J : ℕ → Ω → Fin (n+1))
    (X : ℕ → Ω → ℝ) : Prop where
  valid : P.Valid
  target : ∀ j, P.target j ∈ Set.Icc (0:ℝ) 1
  range : ∀ k, ∀ᵐ ω ∂μ, X k ω ∈ Set.Icc (0:ℝ) 1
  measured : ∀ t, Measurable (capital P J X t)
  splitIntegrable : ∀ t i, Integrable (fun ω => splitLoss (J t ω) (X t ω) i) μ
  fresh : ∀ t i (g : ℝ → ℝ), Measurable g →
    Integrable (fun ω => g (capital P J X t ω)) μ →
    (∫ ω, splitLoss (J t ω) (X t ω) i * g (capital P J X t ω) ∂μ) =
      endpointMass P i * (∫ ω, g (capital P J X t ω) ∂μ)

omit [IsProbabilityMeasure μ] in
theorem PowerLaw.positive (h : PowerLaw μ P J X) (t : ℕ) :
    ∀ᵐ ω ∂μ, 0 < capital P J X t ω := by
  filter_upwards [ae_all_iff.mpr h.range] with ω hw
  exact Finset.prod_pos fun k _ => factor_pos h.valid _ (hw k).2

/-- Successive chord comparison. Integrability follows alongside
the expectation bound, even for functions unbounded near zero. -/
theorem PowerLaw.compare (h : PowerLaw μ P J X) (N : ℕ) {f : ℝ → ℝ}
    (mf : Measurable f) (nn : ∀ x, 0 < x → 0 ≤ f x) (conv : Chord f) :
    Integrable (fun ω => f (capital P J X N ω)) μ ∧
    (∫ ω, f (capital P J X N ω) ∂μ) ≤ ∑ x : Fin N → Endpoint n,
        pathMass (endpointMass P) x * f (∏ i, endpointG P (x i)) := by
  induction N generalizing f with
  | zero => simp [capital,pathMass]
  | succ k ih =>
    let g := fun i x => f (x * endpointG P i)
    have mg (i) : Measurable (g i) := mf.comp (measurable_id.mul measurable_const)
    have recu (i) := ih (mg i)
      (fun _ hx => nn _ (mul_pos hx (endpoint_pos h.valid i))) (by
        intro a b x ha hb hx
        unfold g
        rw [add_mul,mul_assoc,mul_assoc]
        exact conv _ _ _ (mul_pos ha (endpoint_pos h.valid i))
          (mul_pos hb (endpoint_pos h.valid i)) hx)
    let u := fun i ω => splitLoss (J k ω) (X k ω) i * g i (capital P J X k ω)
    have iu (i) : Integrable (u i) μ := by
      refine (recu i).1.bdd_mul (c:=1) (h.splitIntegrable k i).aestronglyMeasurable ?_
      filter_upwards [h.range k] with ω hx
      have hu := split_range hx (J k ω) i
      rw [Real.norm_eq_abs,abs_of_nonneg hu.1]
      exact hu.2
    have isum : Integrable (fun ω => ∑ i, u i ω) μ :=
      integrable_finsetSum _ fun i _ => iu i
    have le : ∀ᵐ ω ∂μ, f (capital P J X (k+1) ω) ≤ ∑ i, u i ω := by
      filter_upwards [h.range k,h.positive k] with ω hx hs
      rw [capital, Finset.prod_range_succ]
      exact one_chord h.valid conv hs hx (J k ω)
    have intg : Integrable (fun ω => f (capital P J X (k+1) ω)) μ := by
      refine isum.mono' (mf.comp (h.measured _)).aestronglyMeasurable ?_
      filter_upwards [le,h.positive (k+1)] with ω hl hp
      rw [Real.norm_eq_abs, abs_of_nonneg (nn _ hp)]
      exact hl
    refine ⟨intg, (integral_mono_ae intg isum le).trans ?_⟩
    rw [integral_finsetSum _ (fun i _ => iu i), endpoint_step]
    apply Finset.sum_le_sum
    intro i _
    exact (h.fresh k i (g i) (mg i) (recu i).1).le.trans
      (mul_le_mul_of_nonneg_left (recu i).2 (endpoint_nn h.valid h.target i))

omit [IsProbabilityMeasure μ] in
private theorem split_cond {ℋ : MeasurableSpace Ω} {t : ℕ}
    (s : Sample μ ℋ P (J t) (X t) (fun j _ => P.target j)) (i : Endpoint n) :
    let W := fun ω => splitLoss (J t ω) (X t ω) i
    Integrable W μ ∧ μ[W | ℋ] =ᵐ[μ] fun _ => endpointMass P i := by
  rcases i with ⟨j,_|_⟩
  · have eq : (fun ω => splitLoss (J t ω) (X t ω) (j,false)) =
        tag (J t) j - tag (J t) j * X t := by
      funext ω
      by_cases h : J t ω = j <;> simp [splitLoss,tag,h]
    dsimp only
    rw [eq]
    refine ⟨(s.itag j).sub (s.iloss j), (condExp_sub (s.itag j) (s.iloss j) ℋ).trans ?_⟩
    filter_upwards [s.prob j,s.mean j] with ω a b
    rw [Pi.sub_apply,a,b]
    simp [endpointMass]
    ring
  · have eq : (fun ω => splitLoss (J t ω) (X t ω) (j,true)) =
        tag (J t) j * X t := by
      funext ω
      by_cases h : J t ω = j <;> simp [splitLoss,tag,h]
    dsimp only
    rw [eq]
    exact ⟨s.iloss j,s.mean j⟩

/-- The same conditional sampling protocol as for validity implies the
two fresh moments used for power when the branch means equal the targets.
The history need only carry the current value of the product. -/
theorem power_of_sample {ℋ : ℕ → MeasurableSpace Ω}
    (v : P.Valid) (u : ∀ j, P.target j ∈ Set.Icc (0:ℝ) 1)
    (rng : ∀ k, ∀ᵐ ω ∂μ, X k ω ∈ Set.Icc (0:ℝ) 1)
    (hist : ∀ t, ℋ t ≤ mΩ)
    (previous : ∀ t, Measurable[ℋ t] (capital P J X t))
    (s : ∀ t, Sample μ (ℋ t) P (J t) (X t) (fun j _ => P.target j)) :
    PowerLaw μ P J X where
  valid := v
  target := u
  range := rng
  measured t := (previous t).mono (hist t) le_rfl
  splitIntegrable t i := (split_cond (s t) i).1
  fresh t i g mg ig := by
    let W := fun ω => splitLoss (J t ω) (X t ω) i
    let F := fun ω => g (capital P J X t ω)
    have intg : Integrable (W*F) μ := by
      refine ig.bdd_mul (c:=1) (split_cond (s t) i).1.aestronglyMeasurable ?_
      filter_upwards [rng t] with ω hx
      have hu := split_range hx (J t ω) i
      rw [Real.norm_eq_abs,abs_of_nonneg hu.1]
      exact hu.2
    have ce : μ[W*F | ℋ t] =ᵐ[μ] fun ω => endpointMass P i * F ω := by
      rw [mul_comm W F] at intg ⊢
      refine (condExp_mul_of_stronglyMeasurable_left
        (mg.comp (previous t)).stronglyMeasurable intg (split_cond (s t) i).1).trans ?_
      filter_upwards [(split_cond (s t) i).2] with ω h
      rw [mul_comm (endpointMass P i)]
      exact congrArg (fun x => F ω * x) h
    change (∫ ω, (W*F) ω ∂μ) = _
    rw [← integral_condExp (hist t), integral_congr_ae ce, integral_const_mul]

private theorem tangent {u a : ℝ} (hu : 0 < u) (ha : 0 < a) :
    (3*u-a)/(2*u*Real.sqrt u) ≤ (Real.sqrt a)⁻¹ := by
  have hu' := Real.sqrt_pos.mpr hu
  have ha' := Real.sqrt_pos.mpr ha
  rw [← one_div,div_le_div_iff₀ (by positivity) ha']
  have b := mul_nonneg (sq_nonneg (Real.sqrt u - Real.sqrt a))
    (show 0 ≤ 2*Real.sqrt u + Real.sqrt a by positivity)
  have e : (Real.sqrt u - Real.sqrt a)^2 * (2*Real.sqrt u + Real.sqrt a) =
      2*(Real.sqrt u)^2*Real.sqrt u-(3*(Real.sqrt u)^2-(Real.sqrt a)^2)*Real.sqrt a := by ring
  rw [e,Real.sq_sqrt hu.le,Real.sq_sqrt ha.le] at b
  linarith only [b]

theorem inverse_chord : Chord (fun x => (Real.sqrt x)⁻¹) := by
  intro a b x ha hb hx
  let u := x*a+(1-x)*b
  have x0 := hx.1
  have x1 := sub_nonneg.mpr hx.2
  have hu : 0 < u := by
    unfold u
    rcases x0.eq_or_lt with h|h
    · simpa [← h] using hb
    · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg x1 hb.le)
  have hh := add_le_add (mul_le_mul_of_nonneg_left (tangent hu ha) x0)
    (mul_le_mul_of_nonneg_left (tangent hu hb) x1)
  refine le_trans (le_of_eq ?_) hh
  change (Real.sqrt u)⁻¹ = _
  have h := Real.sqrt_pos.mpr hu
  field_simp
  unfold u
  ring

theorem major_chord (α : ℝ) : Chord (major α) := by
  intro a b x _ _ hx
  have h := sub_nonneg.mpr hx.2
  unfold major
  apply max_le
  · exact add_nonneg (mul_nonneg hx.1 (le_max_left ..))
      (mul_nonneg h (le_max_left ..))
  · refine le_trans (le_of_eq ?_)
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) hx.1)
        (mul_le_mul_of_nonneg_left (le_max_right ..) h))
    ring

def survives (P : Plan n) (J : ℕ → Ω → Fin (n+1)) (X : ℕ → Ω → ℝ)
    (α : ℝ) (N : ℕ) : Set Ω := {ω | ∀ k : ℕ, k ≤ N → capital P J X k ω < 1/α}

omit [IsProbabilityMeasure μ] in
theorem PowerLaw.measurable_survives (h : PowerLaw μ P J X) (α : ℝ) (N : ℕ) :
    MeasurableSet (survives P J X α N) := by
  simp only [survives, Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_lt (h.measured k) measurable_const

private theorem miss_integral (h : PowerLaw μ P J X) (N : ℕ)
    {α : ℝ} {f : ℝ → ℝ} (nn : ∀ x, 0 < x → 0 ≤ f x)
    (hi : ∀ x, 0 < x → x < 1/α → 1 ≤ f x)
    (intg : Integrable (fun ω => f (capital P J X N ω)) μ) :
    μ.real (survives P J X α N) ≤ ∫ ω, f (capital P J X N ω) ∂μ := by
  classical
  have hm := h.measurable_survives α N
  rw [← integral_indicator_one hm]
  apply integral_mono_ae ((integrable_const _).indicator hm) intg
  filter_upwards [h.positive N] with ω hp
  rw [Set.indicator_apply]
  split
  · rename_i e
    exact hi _ hp (e N le_rfl)
  · exact nn _ hp

theorem PowerLaw.inverse_moment (h : PowerLaw μ P J X) (N : ℕ) :
    Integrable (fun ω => (Real.sqrt (capital P J X N ω))⁻¹) μ ∧
    (∫ ω, (Real.sqrt (capital P J X N ω))⁻¹ ∂μ) ≤
      (inverseMoment (endpointMass P) (endpointG P))^N := by
  have r := h.compare N Real.continuous_sqrt.measurable.inv
    (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) inverse_chord
  refine ⟨r.1, r.2.trans (le_of_eq ?_)⟩
  unfold inverseMoment
  rw [← path_sum (fun i => endpointMass P i * (Real.sqrt (endpointG P i))⁻¹)]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp
  rw [Real.sqrt_prod Finset.univ (fun i _ => (endpoint_pos h.valid (x i)).le)]
  simp [pathMass,Finset.prod_mul_distrib]

/-- Appendix G Markov bound under fresh first moments, valid also for
arbitrary interior mass. -/
theorem PowerLaw.markov (h : PowerLaw μ P J X) {α : ℝ} (ha : 0 < α) (N : ℕ) :
    μ.real (survives P J X α N) ≤
      Real.sqrt (1/α) * (inverseMoment (endpointMass P) (endpointG P))^N := by
  obtain ⟨intg,le⟩ := h.inverse_moment N
  have intg' : Integrable (fun ω => Real.sqrt (1/α) * (Real.sqrt (capital P J X N ω))⁻¹) μ :=
    intg.const_mul _
  refine le_trans (miss_integral h N (f:=fun x => Real.sqrt (1/α) * (Real.sqrt x)⁻¹)
    (by intros; positivity) ?_ intg') ?_
  · intro x hp hl
    rw [← div_eq_mul_inv]
    exact (one_le_div (Real.sqrt_pos.mpr hp)).mpr (Real.sqrt_le_sqrt hl.le)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left le (Real.sqrt_nonneg _)

/-- The convex majorant must be applied before changing measure. -/
theorem PowerLaw.fractional (h : PowerLaw μ P J X) {α : ℝ} (ha : 0 < α) (N : ℕ) :
    μ.real (survives P J X α N) ≤ ∑ x : Fin N → Endpoint n,
      pathMass (endpointMass P) x * major α (∏ i, endpointG P (x i)) := by
  have nn : ∀ x, 0 < x → 0 ≤ major α x := fun _ _ => le_max_left ..
  have mf : Measurable (major α) :=
    (show Continuous (major α) by unfold major; fun_prop).measurable
  have r := h.compare N mf nn (major_chord α)
  refine le_trans (miss_integral h N nn ?_ r.1) r.2
  intro x _ hx
  apply le_max_of_le_right
  linarith only [(lt_div_iff₀ ha).mp hx]

end
end Birrell.Stat
