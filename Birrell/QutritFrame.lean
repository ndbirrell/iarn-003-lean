module

public import Birrell.QutritInequalities
public import Birrell.QutritInterlace
public import Birrell.QutritMoment
public import Birrell.QutritSpectrum

/-! The two spectral bounds for a triple of rank-one qutrit projectors.
The projectors need not be independent or distinct. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

def RayProjector (P : M 3 3) : Prop := ∃ v : M 3 1, vᴴ * v = 1 ∧ P = v * vᴴ

theorem RayProjector.psd {P : M 3 3} (h : RayProjector P) : P.PosSemidef := by
  obtain ⟨v,_,rfl⟩ := h
  exact posSemidef_self_mul_conjTranspose v

theorem RayProjector.tr {P : M 3 3} (h : RayProjector P) : P.trace = 1 := by
  obtain ⟨v,hv,rfl⟩ := h
  rw [trace_mul_comm,hv,trace_one]
  simp

theorem RayProjector.square {P : M 3 3} (h : RayProjector P) : P*P = P := by
  obtain ⟨v,hv,rfl⟩ := h
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ, hv, Matrix.one_mul]

def frameSum (P : Fin 3 → M 3 3) := ∑ j, P j
def frameCut (P : Fin 3 → M 3 3) (j : Fin 3) := frameSum P - (2:ℂ) • P j

variable {P : Fin 3 → M 3 3}

theorem frame_psd (hp : ∀ j, RayProjector (P j)) : (frameSum P).PosSemidef := by
  rw [frameSum, Fin.sum_univ_three]
  exact ((hp 0).psd.add (hp 1).psd).add (hp 2).psd

theorem frame_rest_psd (hp : ∀ j, RayProjector (P j)) (j : Fin 3) :
    (frameSum P - P j).PosSemidef := by
  rw [frameSum, Fin.sum_univ_three]
  fin_cases j
  · convert (hp 1).psd.add (hp 2).psd using 1
    simp
    abel
  · convert (hp 0).psd.add (hp 2).psd using 1
    simp
    abel
  · simpa using (hp 0).psd.add (hp 1).psd

theorem frame_trace (hp : ∀ j, RayProjector (P j)) : (frameSum P).trace = 3 := by
  norm_num [frameSum, trace_sum, fun j => (hp j).tr]

theorem cut_trace (hp : ∀ j, RayProjector (P j)) (j : Fin 3) :
    (frameCut P j).trace = 1 := by
  norm_num [frameCut, trace_sub, trace_smul, frame_trace hp, (hp j).tr]

theorem cut_hermitian (hp : ∀ j, RayProjector (P j)) (j : Fin 3) :
    (frameCut P j).IsHermitian := by
  show (frameCut P j)ᴴ = frameCut P j
  simp [frameCut,(frame_psd hp).isHermitian.eq,(hp j).psd.isHermitian.eq]

theorem frame_overlap (P : Fin 3 → M 3 3) :
    (frameSum P * frameSum P).trace.re = ∑ j, (frameSum P * P j).trace.re := by
  have e (A : M 3 3) : (A * frameSum P).trace.re = ∑ j, (A * P j).trace.re := by
    rw [frameSum, Matrix.mul_sum, trace_sum, Complex.re_sum]
  exact e _

theorem frame_squares (hp : ∀ j, RayProjector (P j)) :
    (frameSum P * frameSum P).trace.re +
      (∑ j, (frameCut P j * frameCut P j).trace.re) = 12 := by
  let A := frameSum P
  have step (j : Fin 3) : (frameCut P j * frameCut P j).trace.re =
      (A*A).trace.re - 4*(A * P j).trace.re + 4 := by
    change ((A - (2:ℂ) • P j) * (A - (2:ℂ) • P j)).trace.re = _
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      (hp j).square, trace_sub, trace_smul, smul_eq_mul, (hp j).tr, trace_mul_comm (P j) A]
    norm_num [Complex.mul_re]
    ring
  simp_rw [step]
  rw [Fin.sum_univ_three]
  have e := frame_overlap P
  rw [Fin.sum_univ_three] at e
  unfold A
  linarith

/-- The two alternatives in the paper's equation for f. Only the first
can attain 9/2. In the second we may replace -min(B) by its positive part. -/
theorem frame_parities (hp : ∀ j, RayProjector (P j))
    (a : QSpec (frameSum P)) (b : ∀ j, QSpec (frameCut P j)) :
    (∑ j, (b j).d 0) - a.d 2 ≤ 9/2 ∧
    a.d 0 + (∑ j, max (-(b j).d 2) 0) < 9/2 := by
  have ha : a.d 0 + a.d 1 + a.d 2 = 3 := by
    rw [← a.trace_eq, frame_trace hp]
    norm_num
  have nn := a.nonneg (frame_psd hp)
  constructor
  · apply first_parity (a.d 0) (a.d 1) (a.d 2) (fun j => (b j).d 0)
      (fun j => (b j).d 1) (fun j => -(b j).d 2) (nn 2) ha
    · intro j
      rw [sub_neg_eq_add, ← (b j).trace_eq, cut_trace hp j, Complex.one_re]
    · intro j
      obtain ⟨v,_,hv⟩ := hp j
      exact qutrit_interlace a.lower v (b j).V (b j).d
        (by rw [← hv]; exact (b j).rep) ((b j).order (by decide))
    · simp only [neg_sq, ← a.square_eq, ← fun j => (b j).square_eq]
      exact frame_squares hp
  · apply second_parity (a.d 0) (a.d 1) (a.d 2)
      (fun j => max (-(b j).d 2) 0) ha (nn 1) (nn 2)
    rw [← a.square_eq, frame_overlap]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨v,hv,ep⟩ := hp j
    obtain ⟨y,unit,ev⟩ := (b j).direction 2
    rw [ep]
    apply column_moment (D := frameSum P - P j) (by rw [← ep,sub_add_cancel])
      (frame_rest_psd hp j) a.upper hv (l := (b j).d 2) unit
    rw [← ep]
    exact ev

end
end Birrell
