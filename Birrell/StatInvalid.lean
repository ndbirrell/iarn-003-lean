module

public import Birrell.CalAudit

/-! Appendix G. Complete invalid outcomes locally, before mixing the seed.
All Born comparisons below hold separately on each input state. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {n D : ℕ} {ρ I E F : M n n} {c : ℝ}

/-- A valid effect plus a given share of the invalid outcome. -/
def fill (E I : M n n) (x : ℝ) := E + (x : ℂ) • I

theorem fill_born (E I ρ : M n n) (x : ℝ) :
    (fill E I x * ρ).trace.re = (E * ρ).trace.re + x * (I * ρ).trace.re := by
  simp [fill,Matrix.add_mul,trace_add,trace_smul,Complex.mul_re]

theorem fill_psd (e : E.PosSemidef) (i : I.PosSemidef) (hc : 0 ≤ c) :
    (fill E I c).PosSemidef := e.add (i.smul (Complex.zero_le_real.mpr hc))

/-- Binary invalids are split evenly between the two effects. -/
theorem binary_completion (e : E.PosSemidef) (f : F.PosSemidef) (i : I.PosSemidef)
    (total : E + F + I = 1) :
    BinaryEffects (fill E I (1/2)) (fill F I (1/2)) := by
  refine ⟨fill_psd e i (by norm_num), fill_psd f i (by norm_num), ?_⟩
  unfold fill
  rw [add_add_add_comm,← add_smul]
  norm_num
  exact total

/-- Recorded binary loss is the probability of a valid error plus
the predeclared fraction c of the invalid probability. -/
theorem binary_dominates (r : Density ρ) (i : I.PosSemidef) (hc : 1/2 ≤ c)
    (total : E + F + I = 1) :
    1 - (fill E I (1/2) * ρ).trace.re ≤ (F * ρ).trace.re + c * (I * ρ).trace.re := by
  have q := congrArg (fun X : M n n => (X * ρ).trace.re) total
  simp only [Matrix.add_mul,trace_add,Complex.add_re,Matrix.one_mul,r.2,Complex.one_re] at q
  rw [fill_born]
  linarith only [q,mul_le_mul_of_nonneg_right hc (pairing_nonneg i r.1)]

/-- If k is an unused label, pad with all three other labels. -/
def pad (k : Fin 4) (L : Fin 4 → M n n) (I : M n n) (j : Fin 4) :=
  fill (L j) I (if j = k then 0 else 1/3)

variable {L : Fin 4 → M n n} {k : Fin 4}

theorem exclusion_completion (l : ∀ j, (L j).PosSemidef) (i : I.PosSemidef)
    (total : (∑ j, L j) + I = 1) (missing : L k = 0) :
    NullExclusion (pad k L I) ∧ Simulated (pad k L I) := by
  suffices h : NullExclusion (pad k L I) from ⟨h,simulated_of_null h⟩
  refine ⟨fun j => fill_psd (l j) i (by split <;> norm_num),?_,k,?_⟩
  · simp only [pad,fill,Finset.sum_add_distrib,← Finset.sum_smul]
    have h : (∑ j : Fin 4, ((if j = k then 0 else 1/3 : ℝ) : ℂ)) = 1 := by
      fin_cases k <;> norm_num [Fin.sum_univ_succ]
    rw [h,one_smul,total]
  · simp [pad,fill,missing]

theorem exclusion_dominates (r : Density ρ) (i : I.PosSemidef) (hc : 1/3 ≤ c) (j : Fin 4) :
    (pad k L I j * ρ).trace.re ≤ (L j * ρ).trace.re + c * (I * ρ).trace.re := by
  rw [pad,fill_born]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((show (if j = k then (0:ℝ) else 1/3) ≤ 1/3 by split <;> norm_num).trans hc)
    (pairing_nonneg i r.1))

/-- Monitor invalids form the residual effect. The same monitor works
for the game and auxiliary branches. -/
theorem monitor_completion {H σ : Fin D → M n n}
    (e : E.PosSemidef) (h : ∀ j, (H j).PosSemidef) (i : I.PosSemidef)
    (total : E + (∑ j, H j) + I = 1) (s : ∀ j, Density (σ j)) :
    Detector E H σ ∧ 1 - E - ∑ j, H j = I := by
  have eq : 1 - E - ∑ j, H j = I := by
    rw [← total]
    abel
  exact ⟨⟨e,h,eq.symm ▸ i,s⟩,eq⟩

/-- All nonsuccesses count as unit loss, for every monitor or audit
input. F is the sum of the valid failure effects. -/
theorem unit_loss (r : Density ρ) (total : E + F + I = 1) :
    1 - (E * ρ).trace.re = (F * ρ).trace.re + (I * ρ).trace.re := by
  have q := congrArg (fun X : M n n => (X * ρ).trace.re) total
  simp only [Matrix.add_mul,trace_add,Complex.add_re,Matrix.one_mul,r.2,Complex.one_re] at q
  linarith

/-- A flag and an invalid outcome together give the trusted failure
effect of the audit. Its sensitivity must be calibrated separately. -/
theorem audit_completion (e : E.PosSemidef) (f : F.PosSemidef) (i : I.PosSemidef)
    (total : E + F + I = 1) (r : Density ρ) :
    (F+I).PosSemidef ∧ (1-(F+I)).PosSemidef ∧
      ((F+I)*ρ).trace.re = 1 - (E * ρ).trace.re := by
  rw [unit_loss r total, Matrix.add_mul,trace_add,Complex.add_re]
  refine ⟨f.add i,?_,rfl⟩
  rw [← total,add_assoc,add_sub_cancel_right]
  exact e

/-- If invalids occur in stochastic naming, the internal POVM is
unchanged. Allocate invalid mass uniformly to any three labels per row.
All four valid names can have positive total probability in this case. -/
theorem stochastic_completion {H : Fin 3 → M n n} {w : Fin 3 → Fin 4 → ℝ}
    {v : Fin 3 → ℝ} (h : ∀ j, (H j).PosSemidef) (total : ∑ j, H j = 1)
    (hw : ∀ j i, 0 ≤ w j i) (hv : ∀ j, 0 ≤ v j)
    (row : ∀ j, (∑ i, w j i) + v j = 1) (k : Fin 4) :
    let bad := ∑ j, (v j : ℂ) • H j
    bad.PosSemidef ∧ Simulated (pad k (process H w) bad) := by
  let x (i : Fin 4) : ℝ := if i = k then 0 else 1/3
  have one : (∑ i, x i) = 1 := by fin_cases k <;> norm_num [x,Fin.sum_univ_succ]
  dsimp only
  constructor
  · rw [← Matrix.nonneg_iff_posSemidef]
    exact Finset.sum_nonneg fun j _ =>
      ((h j).smul (Complex.zero_le_real.mpr (hv j))).nonneg
  refine ⟨H,fun j i => w j i + x i * v j,h,total,?_,?_,?_⟩
  · exact fun j i => add_nonneg (hw j i) (mul_nonneg (by unfold x; split <;> norm_num) (hv j))
  · intro j
    rw [Finset.sum_add_distrib,← Finset.sum_mul,one,one_mul,row]
  · funext i
    simp only [process,pad,fill,x,Complex.ofReal_add,Complex.ofReal_mul,
      add_smul,Finset.sum_add_distrib,Finset.smul_sum,mul_smul]

/-- Recorded exclusion loss after a uniform letter draw. -/
theorem exclusion_mean {σ : Fin 4 → M n n} (r : ∀ j, Density (σ j)) (i : I.PosSemidef)
    (hc : 1/3 ≤ c) :
    matchLoss σ (pad k L I)/4 ≤
      (∑ j, ((L j * σ j).trace.re + c * (I * σ j).trace.re))/4 :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ =>
    exclusion_dominates (r j) i hc j) (by norm_num)

/-- The recorded loss equals one minus the valid success probability,
with credit 1-c for the invalid effect. Average over the twelve equally
likely question and letter pairs. -/
theorem binary_mean {σ : Fin 4 → M n n} {A B J : Fin 3 → M n n}
    (r : ∀ j, Density (σ j)) (h : ∀ t, (J t).PosSemidef) (hc : 1/2 ≤ c) :
    1 - paperSuccess σ (fun t => fill (A t) (J t) (1/2))
      (fun t => fill (B t) (J t) (1/2)) ≤
      (∑ t, ∑ j, (1 - (correctEffect A B t j * σ j).trace.re -
        (1-c) * (J t * σ j).trace.re))/12 := by
  let A' := fun t => fill (A t) (J t) (1/2)
  let B' := fun t => fill (B t) (J t) (1/2)
  have eq (t j) : correctEffect A' B' t j = fill (correctEffect A B t j) (J t) (1/2) := by
    fin_cases t <;> fin_cases j <;> rfl
  have hsum : (∑ t, ∑ j, (1 - (correctEffect A' B' t j * σ j).trace.re)) ≤
      (∑ t, ∑ j, (1 - (correctEffect A B t j * σ j).trace.re -
        (1-c) * (J t * σ j).trace.re)) := by
    refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun j _ => ?_
    rw [eq,fill_born]
    linarith only [mul_le_mul_of_nonneg_right hc (pairing_nonneg (h t) (r j).1)]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hsum ⊢
  unfold paperSuccess
  unfold A' B' at hsum
  linarith only [hsum]

end
end Birrell.Stat
