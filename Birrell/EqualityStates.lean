module

public import Birrell.EqualityParity

/-! Saturating the four letter tests forces their density matrices.
No purity assumption is required. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder
noncomputable section

variable {P : Fin 3 → M 3 3} {Q : M 3 3} {ρ : Fin 4 → M 3 3}

theorem RayProjector.complement_psd (h : RayProjector Q) : (1 - Q).PosSemidef := by
  have p := posSemidef_conjTranspose_mul_self (1 - Q)
  rwa [conjTranspose_sub, conjTranspose_one, h.psd.isHermitian.eq,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h.square,
    sub_self, sub_zero] at p

theorem bias_by_letter (P : Fin 3 → M 3 3) (ρ : Fin 4 → M 3 3) :
    rayBias P ρ = -(frameSum P * ρ 0).trace.re +
      ∑ j : Fin 3, (frameCut P j * ρ j.succ).trace.re := by
  simp [rayBias, frameCut, frameSum, walsh, Fin.sum_univ_three, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, trace_sub,
    trace_add, trace_smul, Complex.mul_re]
  ring

/-- The gap to the upper bound is a sum of nonnegative overlaps with
the forbidden directions for each letter. -/
theorem TrineFrame.state_gap (g : TrineFrame Q P) (hρ : ∀ i, Density (ρ i)) :
    9/2 - rayBias P ρ = 3/2 * ((1-Q) * ρ 0).trace.re +
      ∑ j : Fin 3, (3/2 * (Q * ρ j.succ).trace.re + 2 * (P j * ρ j.succ).trace.re) := by
  rw [bias_by_letter]
  have e (j : Fin 3) : (frameCut P j * ρ j.succ).trace.re =
      3/2 - (3/2 * (Q * ρ j.succ).trace.re + 2 * (P j * ρ j.succ).trace.re) := by
    rw [frameCut, g.total, Matrix.sub_mul, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.smul_mul, trace_sub, trace_smul, trace_sub, trace_smul,
      (hρ j.succ).2]
    norm_num [Complex.mul_re]
    ring
  simp_rw [e]
  rw [g.total, Matrix.smul_mul, trace_smul, Finset.sum_sub_distrib]
  norm_num [Complex.mul_re]
  ring

theorem TrineFrame.states_eq (g : TrineFrame Q P) (hρ : ∀ i, Density (ρ i))
    (h : rayBias P ρ = 9/2) :
    ρ 0 = Q ∧ ∀ j : Fin 3, ρ j.succ = 1 - Q - P j := by
  have gap := g.state_gap hρ
  rw [h, sub_self] at gap
  have axis := psd_trace_nonneg g.axis.complement_psd (hρ 0).1
  have q (j : Fin 3) := psd_trace_nonneg g.axis.psd (hρ j.succ).1
  have p (j : Fin 3) := psd_trace_nonneg (g.rays j).psd (hρ j.succ).1
  let loss (j : Fin 3) :=
    3/2 * (Q * ρ j.succ).trace.re + 2 * (P j * ρ j.succ).trace.re
  have nn (j) (_ : j ∈ Finset.univ) : 0 ≤ loss j := by
    unfold loss
    linarith only [q j, p j]
  have z : (∑ j, loss j) = 0 := by
    have hh := Finset.sum_nonneg nn
    unfold loss at *
    linarith
  constructor
  · apply density_supported g.axis (hρ 0)
    have e : ((1-Q) * ρ 0).trace.re = 0 := by
      unfold loss at z
      linarith
    have hz := psd_trace_zero g.axis.complement_psd (hρ 0).1 e
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at hz
  · intro j
    apply density_supported (g.complement.rays j) (hρ j.succ)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg nn).mp z j (Finset.mem_univ _)
    unfold loss at hj
    have qz := psd_trace_zero g.axis.psd (hρ j.succ).1 (by linarith only [hj,p j,q j])
    have pz := psd_trace_zero (g.rays j).psd (hρ j.succ).1 (by linarith only [hj,p j,q j])
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, qz, pz, sub_zero, sub_zero]

/-- In the distinguished ordering the first state is a pure axis and
the other three are a tight frame of pure states in its orthogonal plane. -/
def TrineLetters (ρ : Fin 4 → M 3 3) : Prop :=
  TrineFrame (ρ 0) (fun j : Fin 3 => ρ j.succ)

theorem equality_states {E F : Fin 3 → M 3 3} (hρ : ∀ i, Density (ρ i))
    (he : ∀ j, BinaryEffects (E j) (F j)) (eq : paperSuccess ρ E F = 7/8) :
    ∃ k : Fin 4, TrineLetters (ρ ∘ relabel k) := by
  obtain ⟨k,Q,P,g,att⟩ := optimal_frame hρ he eq
  obtain ⟨base,pairs⟩ := g.states_eq (fun i => hρ (relabel k i)) att
  refine ⟨k,?_⟩
  unfold TrineLetters
  simp only [Function.comp_apply, base, pairs]
  exact g.complement

end
end Birrell
