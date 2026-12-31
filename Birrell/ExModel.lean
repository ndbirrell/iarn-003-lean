module

public import Birrell.ExBase

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

open MeasureTheory Filter

inductive Budget | mean | cap
inductive Count | three | four

def valid (k : Count) (D : Fin 4 → Mat) :=
  (∀ i, (D i).PosSemidef) ∧ ∑ i,D i = 1 ∧ (k = .three → ∃ i, D i = 0)

def success (O : Fin 3 → Mat) (ρ : Fin 4 → Mat) :=
  1/2 + (∑ j, response (withPrior ρ) O j)/6

def trial (ν : Budget) (k : Count) (e c p l : ℝ) : Prop :=
  ∃ (d : ℕ) (ρ : Fin 4 → M d d) (P : M d d) (O : Fin 3 → M d d) (D : Fin 4 → M d d),
    (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
    (∀ j, BinaryObservable (O j)) ∧ valid k D ∧
    (ν = .cap → ∀ i, 1-(P*ρ i).trace.re ≤ e) ∧
    c = paperCost P ρ ∧ p = success O ρ ∧ l = matchLoss ρ D

/-- A seed may change the finite dimension and the omitted label.
Only the three real observables being averaged need to be integrable. -/
def strategy (ν : Budget) (k : Count) (e p l : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (c u v : Ω → ℝ), Integrable c μ ∧ Integrable u μ ∧ Integrable v μ ∧
    (∀ᵐ w ∂μ, trial ν k e (c w) (u w) (v w)) ∧
    (ν = .mean → (∫ w,c w ∂μ) ≤ e) ∧ p = (∫ w,u w ∂μ) ∧ l = ∫ w,v w ∂μ

def attainable (ν : Budget) (k : Count) (e γ : ℝ) : Set ℝ :=
  {z | ∃ p l, strategy ν k e p l ∧ z = p-γ*l}

def optimum (ν : Budget) (k : Count) (e γ : ℝ) := sSup (attainable ν k e γ)
def optimizedGap (ν : Budget) (e γ : ℝ) := R e - optimum ν .three e γ

def slack (e c p : ℝ) := 12*C e*(R e - p) + 8*(1-2*e)*(c-e)

def pureScore (A : Matrix ι (Fin 4) ℂ) (O : Fin 3 → Mat) :=
  1/2 + (∑ j, response (pureLetters A) O j)/6

theorem C_pos {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) : 0 < C e :=
  Real.sqrt_pos.mpr (by unfold S;nlinarith)

theorem as_margin {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) (v : Fin 3 → ℝ) (c : ℝ) :
    slack e c (1/2+(∑ j,v j)/6) = margin e (fun _ => C e) v c := by
  simp only [slack,margin,R,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum]
  push_cast
  nlinarith [C_sq lo hi]

variable {ν : Budget} {k : Count} {e c p l : ℝ}

theorem trial.single (h : trial ν k e c p l) (hc : c ≤ e) : strategy ν k e p l := by
  refine ⟨Unit,⊤,Measure.dirac (),inferInstance,fun _ => c,fun _ => p,fun _ => l,
    integrable_const _,integrable_const _,integrable_const _,Eventually.of_forall fun _ => h,
    fun _ => ?_,?_,?_⟩ <;> simp [hc]

theorem trial.cap (h : trial .cap k e c p l) : c ≤ e := by
  obtain ⟨d,ρ,P,O,D,_,_,_,_,_,bd,rfl,_,_⟩ := h
  rw [paperCost,Matrix.mul_sum,trace_sum,Complex.re_sum]
  simp [Fin.sum_univ_succ]
  linarith [bd rfl 0,bd rfl 1,bd rfl 2,bd rfl 3]

theorem trial.nonneg (h : trial ν k e c p l) : 0 ≤ l := by
  obtain ⟨d,ρ,P,O,D,hρ,_,_,_,hd,_,_,_,rfl⟩ := h
  exact Finset.sum_nonneg fun i _ => pairing_nonneg (hd.1 i) (hρ i).1

theorem trial.base (h : trial ν k e c p l) (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    0 ≤ slack e c p := by
  obtain ⟨d,ρ,P,O,D,hρ,hp,hr,ho,_,_,rfl,rfl,_⟩ := h
  rw [success,as_margin lo hi,paper_cost_eq]
  exact (mixed_margin lo hi hp hr.le ho hρ _).1

theorem strategy.nonneg (h : strategy ν k e p l) : 0 ≤ l := by
  obtain ⟨Ω,m,μ,hμ,c,u,v,_,_,_,ht,_,_,rfl⟩ := h
  exact integral_nonneg_of_ae (ht.mono fun _ t => t.nonneg)

/-- Integrate an affine lower bound. The cost term has a nonnegative coefficient. -/
theorem strategy.support (h : strategy ν k e p l) (hi : e ≤ 1/2)
    {K r s : ℝ} (hk : 0 ≤ K)
    (cert : ∀ x y z, trial ν k e x y z → r ≤ K*slack e x y + s*z) :
    r ≤ K*(12*C e*(R e-p)) + s*l := by
  obtain ⟨Ω,m,μ,hμ,c,u,v,ic,iu,iv,ht,bd,rfl,rfl⟩ := h
  have hc : (∫ w,c w ∂μ) ≤ e := by
    cases ν with
    | mean => exact bd rfl
    | cap => simpa using integral_mono_ae ic (integrable_const e) (ht.mono fun _ t => t.cap)
  have i : Integrable (fun w => 12*C e*(R e-u w)) μ := ((integrable_const _).sub iu).const_mul _
  have j : Integrable (fun w => 8*(1-2*e)*(c w-e)) μ := (ic.sub (integrable_const _)).const_mul _
  have a : Integrable (fun w => K*slack e (c w) (u w)) μ := (i.add j).const_mul _
  have b : Integrable (fun w => s*v w) μ := iv.const_mul _
  have z := integral_mono_ae (integrable_const r) (a.add b)
    (ht.mono fun _ t => cert _ _ _ t)
  simp only [Pi.add_apply,integral_add a b,integral_const_mul] at z
  simp only [slack,integral_add i j,integral_const_mul,
    integral_sub (integrable_const _) iu,integral_sub ic (integrable_const _),
    integral_const,probReal_univ,one_smul] at z
  have n := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 8*(1-2*e) by linarith)
    (sub_nonpos.mpr hc)
  linarith [mul_nonpos_of_nonneg_of_nonpos hk n]

theorem strategy.ceiling (h : strategy ν k e p l) (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    p ≤ R e := by
  have z := h.support hi (r:=0) (s:=0) (K:=1) zero_le_one
    (fun _ _ _ t => by simpa using t.base lo hi)
  apply le_of_mul_le_mul_left _ (C_pos lo hi)
  linarith

end
end Birrell.Decode
