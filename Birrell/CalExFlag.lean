module

public import Birrell.CalExFrame
public import Birrell.CalAudit

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal.Ex
open Matrix Lat.Trine Monitor Ten
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section

set_option maxHeartbeats 900000


variable {k : ℕ} {t : ℝ}

def clear (k : ℕ) (t : ℝ) := frame k t * (frame k t)ᴴ + aux k
def flag (k : ℕ) (t : ℝ) := 1 - clear k t

theorem clear_ok (h : (k:ℝ)*t^2 = 1) :
    IsStarProjection (clear k t) ∧ (clear k t).trace=4 := by
  have u := frame_unit h
  have p := (aux_ok k).1
  have a : (frame k t)ᴴ * aux k = 0 := by
    have e := congrArg Matrix.conjTranspose (aux_frame k t)
    rwa [conjTranspose_mul,show (aux k)ᴴ=aux k from p.isSelfAdjoint,conjTranspose_zero] at e
  have j : frame k t * (frame k t)ᴴ * frame k t = frame k t := by
    rw [Matrix.mul_assoc,u,Matrix.mul_one]
  refine ⟨⟨?_,?_⟩,?_⟩
  · change clear k t * clear k t = clear k t
    rw [clear,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      ← Matrix.mul_assoc,j,Matrix.mul_assoc (frame k t) _ (aux k),a,Matrix.mul_zero,
      ← Matrix.mul_assoc,aux_frame,Matrix.zero_mul,show aux k*aux k = aux k from p.isIdempotentElem,
      add_zero,zero_add]
  · change (clear k t)ᴴ = _
    rw [clear,conjTranspose_add,conjTranspose_mul,conjTranspose_conjTranspose,
      show (aux k)ᴴ=aux k from p.isSelfAdjoint]
  · rw [clear,trace_add,trace_mul_comm,u,(aux_ok k).2.1.2]
    norm_num

theorem flag_frame (h : (k:ℝ)*t^2 = 1) : flag k t * frame k t = 0 := by
  rw [flag,clear,Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul,Matrix.mul_assoc,
    frame_unit h,Matrix.mul_one,aux_frame,add_zero,sub_self]

theorem flag_aux (k : ℕ) (t : ℝ) : flag k t * aux k = 0 := by
  have p := (aux_ok k).1
  have a : (frame k t)ᴴ * aux k = 0 := by
    have e := congrArg Matrix.conjTranspose (aux_frame k t)
    rwa [conjTranspose_mul,show (aux k)ᴴ=aux k from p.isSelfAdjoint,conjTranspose_zero] at e
  rw [flag,clear,Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul,Matrix.mul_assoc,
      a,Matrix.mul_zero,show aux k*aux k=aux k from p.isIdempotentElem,zero_add,sub_self]

theorem flag_eq (k : ℕ) (t : ℝ) :
    flag k t = 1-home k-vecMulVec (w k t) (star (w k t)) := by
  suffices clear k t = home k + vecMulVec (w k t) (star (w k t)) by
    rw [flag,this,sub_add_eq_sub_sub]
  ext i j
  simp only [clear,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_three,conjTranspose_apply,
    frame,of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,aux,home,diagonal_apply,
    vecMulVec_apply,Pi.star_apply]
  by_cases e : i=j
  · subst j
    by_cases h0 : i.val=0
    · simp [h0]
    by_cases h1 : i.val=1
    · simp [h1]
    by_cases h2 : i.val=2
    · simp [h2,add_comm]
    simp [h0,h1,h2,show ¬i.val<3 by omega]
  · by_cases h0 : i.val=0
    · simp [h0,e,show j.val≠0 by omega]
    by_cases h1 : i.val=1
    · simp [h1,e,show j.val≠1 by omega]
    simp [h0,h1,e]

theorem flag_w (h : (k:ℝ)*t^2 = 1) : flag k t *ᵥ (w k t) = 0 := by
  have e : w k t = Matrix.col (frame k t) 2 := rfl
  rw [e,← Matrix.col_mul_eq_mulVec_col,flag_frame h]
  rfl

theorem flag_basis (i : Fin (k+3)) (e : 3 ≤ i.val) :
    (flag k t i i).re = 1-t^2 := by
  simp [flag_eq,home,vecMulVec,w,not_lt.mpr e,
    Complex.mul_re,sq]

theorem not_certified (h : (k:ℝ)*t^2 = 1) {κ : ℝ} (a : 0 < κ) :
    ¬Certified 3 κ (flag k t) := by
  rintro ⟨R,r,j,c⟩
  obtain ⟨p,q⟩ := clear_ok h
  have b := pairing_nonneg (Lat.star_pos p) c
  have s := pairing_nonneg (Lat.star_pos p.one_sub) (Lat.star_pos r)
  have l := projection_rank_trace r
  rw [j] at l
  norm_num at l
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re] at s
  have z : clear k t * flag k t = 0 := by
    rw [flag,Matrix.mul_sub,Matrix.mul_one,show clear k t*clear k t = clear k t from p.isIdempotentElem,
      sub_self]
  rw [Matrix.mul_sub,z,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,trace_sub,
    trace_zero,trace_smul,trace_sub,q,smul_eq_mul] at b
  norm_num [Complex.mul_re] at b
  nlinarith

end
end Birrell.Cal.Ex
