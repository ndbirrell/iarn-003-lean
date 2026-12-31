module
public import Birrell.ExTiltMatrix

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Birrell.Decode
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Tilt

/-- Fourier rays including the phases and an unused direction assigned
to the first selected label. -/
def R (v s u w x y : ℂ) : M 4 4 :=
  !![0,s,s*(v-1)/2,s*(-v-1)/2;
     0,u*s*star x,u*s*star x,u*s*star x;
     0,-w*s*star x,-w*s*star x,-w*s*star x;
     0,s*star y,s*(-v-1)*star y/2,s*(v-1)*star y/2]

def W (u w : ℂ) : M 4 4 :=
  !![0,0,0,0;
     0,w,0,0;
     0,u,0,0;
     0,0,0,0]

def D (V B : M 4 4) (i : Fin 4) : M 4 4 :=
  colOuter V V i + colOuter B B i

structure Mode (u w b c z : ℂ) : Prop where
  su : (starRingEnd ℂ) u = u
  sw : (starRingEnd ℂ) w = w
  len : u^2 + w^2 = 1
  same : b*u+c*w = z
  orth : b*w-c*u = 0

theorem rayTrace (V A : M 4 4) (i : Fin 4) :
    (colOuter V V i * letters4 A i).trace.re =
      4 * Complex.normSq ((Vᴴ*A) i i) := by
  have h : (colOuter V V i * colOuter A A i).trace =
      (starRingEnd ℂ) ((Vᴴ*A) i i) * ((Vᴴ*A) i i) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,colOuter,Matrix.of_apply,
      Matrix.conjTranspose_apply,Complex.star_def,map_sum,map_mul,starRingEnd_self_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [letters4, Matrix.mul_smul,trace_smul,h,← Complex.normSq_eq_conj_mul_self]
  simp

theorem positive (A : M 4 4) (i) : (colOuter A A i).PosSemidef := by
  let B : M 4 1 := of fun k _ => A k i
  have e : colOuter A A i = B * Bᴴ := by
    ext; simp [B,Matrix.mul_apply,colOuter]
  rw [e]; exact posSemidef_self_mul_conjTranspose _

variable {v s u w x y b c z : ℂ}

theorem complete (h : Wave v s) (m : Mode u w b c z)
    (hx : (starRingEnd ℂ) x*x = 1) (hy : (starRingEnd ℂ) y*y = 1) :
    NullExclusion (D (R v s u w x y) (W u w)) := by
  refine ⟨fun i => (positive _ _).add (positive _ _),?_,0,?_⟩
  · simp only [D,Finset.sum_add_distrib,sum_colOuter]
    have mid := m.len
    ext i j : 2
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [R,W,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,
        Complex.star_def,map_ofNat,h.sv,h.ss,m.su,m.sw] <;>
      ring_nf <;> norm_num [h.vv,h.sq] <;> first | ring1 | linear_combination u^2 * hx + mid | linear_combination w^2 * hx + mid | linear_combination -u*w * hx | linear_combination hy
  · ext i j : 2
    fin_cases i <;> simp [R,W,D,colOuter]

theorem exactLoss (h : Wave v s) (m : Mode u w b c z) (a d r x y : ℂ) :
    matchLoss (letters4 (X v s r a b c d)) (D (R v s u w x y) (W u w)) =
      Complex.normSq (a+x*z+y*d)/3 := by
  let A := X v s r a b c d
  let U := R v s u w x y
  let B := W u w
  have pt (i : Fin 3) : (Uᴴ*A) i.succ i.succ = (a+x*z+y*d)/6 := by
    rw [← m.same]
    fin_cases i <;> norm_num [U,A,R,X,Matrix.mul_apply,Fin.sum_univ_succ,
      Complex.star_def,map_ofNat,h.sv,h.ss,m.su,m.sw] <;>
      ring_nf <;> norm_num [h.vv,h.sq] <;> ring
  have pt' (i : Fin 4) : (Bᴴ*A) i i = 0 := by
    fin_cases i <;> norm_num [B,A,W,X,Matrix.mul_apply,Fin.sum_univ_succ,
      Complex.star_def,m.su,m.sw]
    linear_combination s/2 * m.orth
  have zero : (Uᴴ*A) 0 0 = 0 := by
    norm_num [U,A,R,X,Matrix.mul_apply,Fin.sum_univ_succ]
  change matchLoss (letters4 A) (D U B) = _
  simp only [matchLoss,D,Matrix.add_mul,trace_add,Complex.add_re,rayTrace,pt']
  rw [Fin.sum_univ_succ,zero]
  simp only [pt,map_zero,mul_zero,add_zero,zero_add]
  norm_num [map_div₀]
  ring

end Tilt
end
end Birrell.Decode
