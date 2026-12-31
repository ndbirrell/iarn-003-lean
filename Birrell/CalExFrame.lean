module

public import Birrell.TenResults

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal.Ex
open Matrix Lat.Trine Monitor Ten
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section

set_option maxHeartbeats 900000


variable {k : ℕ} {t : ℝ}

def home (k : ℕ) : M (k+3) (k+3) :=
  Matrix.diagonal (fun i => if i.val < 3 then 1 else 0)

def aux (k : ℕ) : M (k+3) (k+3) :=
  Matrix.diagonal (fun i => if i.val = 2 then 1 else 0)

def w (k : ℕ) (t : ℝ) : Fin (k+3) → ℂ := fun i => if i.val < 3 then 0 else t

def frame (k : ℕ) (t : ℝ) : M (k+3) 3 :=
  Matrix.of fun i j => ![if i.val=0 then 1 else 0,if i.val=1 then 1 else 0,w k t i] j

theorem home_ok (k : ℕ) : IsStarProjection (home k) ∧ (home k).rank = 3 := by
  have p : IsStarProjection (home k) := by
    constructor
    · change home k * home k = home k
      rw [home,diagonal_mul_diagonal]
      congr 1
      ext i
      split <;> simp
    · change (home k)ᴴ = _
      simp [home]
  have a : (home k).trace = 3 := by
    rw [home,trace_diagonal,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [Fin.val_succ,Fin.val_zero]
    norm_num [show ∀ x : ℕ, ¬x+1+1+1<3 from by omega]
  have b := projection_rank_trace p
  rw [a] at b
  exact ⟨p,by exact_mod_cast b.symm⟩

theorem aux_ok (k : ℕ) : IsStarProjection (aux k) ∧ Density (aux k) ∧ home k * aux k = aux k := by
  have p : IsStarProjection (aux k) := by
    constructor
    · change aux k * aux k = aux k
      rw [aux,diagonal_mul_diagonal]
      congr 1
      ext i
      split <;> simp
    · change (aux k)ᴴ = _
      simp [aux]
  refine ⟨p,⟨Lat.star_pos p,?_⟩,?_⟩
  · rw [aux,trace_diagonal,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [Fin.val_succ,Fin.val_zero]
    norm_num
  · rw [aux,home,diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : i.val=2 <;> simp [h]

theorem frame_unit (h : (k:ℝ)*t^2 = 1) : (frame k t)ᴴ * frame k t = 1 := by
  have H : (k:ℂ)*((t:ℂ)*(t:ℂ)) = 1 := by rw [← sq]; exact_mod_cast h
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [conjTranspose_apply,frame,of_apply,w,Fin.val_succ,Fin.val_zero]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.one_apply,nsmul_eq_mul,H,show ∀ x : ℕ, ¬x+1+1+1<3 from by omega]

theorem aux_frame (k : ℕ) (t : ℝ) : aux k * frame k t = 0 := by
  ext i j
  rw [aux,diagonal_mul]
  by_cases h : i.val=2
  · fin_cases j <;> simp only [frame,of_apply,w,h] <;> norm_num
  simp [h]

theorem home_frame (k : ℕ) (t : ℝ) : (frame k t)ᴴ * home k * frame k t = pl := by
  ext i j
  rw [Matrix.mul_assoc,home,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [diagonal_mul,conjTranspose_apply,frame,of_apply,w,Fin.val_succ,Fin.val_zero]
  fin_cases i <;> fin_cases j <;>
    norm_num [pl,edge,letter,outer,Lat.Trine.ket,vecMulVec,Matrix.one_apply,phase,show ∀ x : ℕ, ¬x+1+1+1<3 from by omega]

end
end Birrell.Cal.Ex
