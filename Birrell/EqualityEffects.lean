module

public import Birrell.EqualityStates

/-! The original POVMs are forced by the preparations. For an oriented
question, the three eigenspaces are the axis Q, its paired ray R and
the remaining ray P. Each term in the score deficit is nonnegative. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder
noncomputable section

variable {Q R P E F : M 3 3}

/-- An exact deficit formula characterises equality for an arbitrary POVM. -/
theorem trine_effect (hq : RayProjector Q) (hr : RayProjector R)
    (hor : Q*R = 0) (ho : R*Q = 0)
    (hp : RayProjector P) (e : P = 1-Q-R) (h : BinaryEffects E F) :
    let M := Q + (1/2:ℂ) • R - (3/2:ℂ) • P
    0 ≤ 3/2 + (F*M).trace.re ∧
    (3/2 + (F*M).trace.re = 0 ↔ E = Q + R) := by
  have p := psd_trace_nonneg h.1 hp.psd
  have q := psd_trace_nonneg h.2.1 hq.psd
  have r := psd_trace_nonneg h.2.1 hr.psd
  have tr : (E*P).trace.re + (F*P).trace.re = 1 := by
    rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul, h.2.2, Matrix.one_mul,
      hp.tr, Complex.one_re]
  have gap : 3/2 + (F * (Q + (1/2:ℂ) • R - (3/2:ℂ) • P)).trace.re =
      (F*Q).trace.re + 1/2 * (F*R).trace.re + 3/2 * (E*P).trace.re := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_sub,
      trace_add, trace_smul, trace_smul]
    norm_num [Complex.mul_re]
    linarith
  dsimp only
  rw [gap]
  refine ⟨by linarith, ?_, ?_⟩
  · intro z
    have fq := psd_trace_zero h.2.1 hq.psd (by linarith)
    have fr := psd_trace_zero h.2.1 hr.psd (by linarith)
    have ep := psd_trace_zero h.1 hp.psd (by linarith)
    have fp : F*P = P := by
      have v := congrArg (fun B : M 3 3 => B*P) h.2.2
      simpa only [Matrix.add_mul,ep,zero_add,Matrix.one_mul] using v
    have f : F = P := by
      conv_rhs => rw [← fp]
      rw [e, Matrix.mul_sub, Matrix.mul_sub, fq, fr, Matrix.mul_one, sub_zero, sub_zero]
    rw [eq_sub_iff_add_eq.mpr h.2.2, f, e]
    abel
  · intro a
    have b : F = 1 - (Q+R) := by
      rw [eq_sub_iff_add_eq.mpr ((add_comm F E).trans h.2.2),a]
    have fq : F*Q = 0 := by
      rw [b, Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul,hq.square,ho,add_zero,sub_self]
    have fr : F*R = 0 := by
      rw [b, Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul,hor,hr.square,zero_add,sub_self]
    have ep : E*P = 0 := by
      rw [e, a, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one, hq.square, hr.square, hor, ho]
      abel
    simp [fq,fr,ep]

variable {ρ : Fin 4 → M 3 3}

/-- Unscaled signed means for the three pair questions. -/
theorem TrineLetters.walsh_eq (g : TrineLetters ρ) (j : Fin 3) :
    walsh ρ j = ρ 0 + (1/2:ℂ) • ρ j.succ - (3/2:ℂ) • (1 - ρ 0 - ρ j.succ) := by
  have t : frameSum (fun k : Fin 3 => ρ k.succ) = (3/2:ℂ) • (1-ρ 0) :=
    TrineFrame.total g
  have e : walsh ρ j = ρ 0 + (2:ℂ) • ρ j.succ - frameSum (fun k : Fin 3 => ρ k.succ) := by
    fin_cases j <;> simp [walsh,frameSum,Fin.sum_univ_three,two_smul] <;> abel
  rw [e,t]
  module

theorem TrineLetters.question (g : TrineLetters ρ) (j : Fin 3)
    (h : BinaryEffects E F) :
    0 ≤ 3/2 + (F * walsh ρ j).trace.re ∧
    (3/2 + (F * walsh ρ j).trace.re = 0 ↔ E = ρ 0 + ρ j.succ) := by
  rw [g.walsh_eq]
  unfold TrineLetters at g
  exact trine_effect g.axis (g.rays j) (g.orthogonal j) (g.orthogonal' j)
    (g.complement.rays j) rfl h

theorem TrineLetters.success_iff (g : TrineLetters ρ) (hρ : ∀ i, Density (ρ i))
    {G H : Fin 3 → M 3 3} (he : ∀ j, BinaryEffects (G j) (H j)) :
    paperSuccess ρ G H = 7/8 ↔ ∀ j : Fin 3, G j = ρ 0 + ρ j.succ := by
  have sum : paperSuccess ρ G H = 7/8 ↔
      (∑ j, (3/2 + (H j * walsh ρ j).trace.re)) = 0 := by
    rw [bias_score hρ he, rayBias, Finset.sum_add_distrib]
    norm_num
    constructor <;> intro h <;> linarith
  rw [sum, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (g.question j (he j)).1)]
  simp only [Finset.mem_univ,true_implies,fun j => (g.question j (he j)).2]

end
end Birrell
