module

public import Birrell.DecodeSign

/-! Exact four-dimensional witnesses for the binary sphere. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

def frameK (x y z : ℝ) : M 4 4 :=
  !![0,x,y,z; x,0,Complex.I*z,-Complex.I*y;
    y,-Complex.I*z,0,Complex.I*x; z,Complex.I*y,-Complex.I*x,0]

theorem frameK_herm (x y z : ℝ) : (frameK x y z).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frameK]

theorem frameK_inv {x y z : ℝ} (hw : x^2+y^2+z^2 = 1) :
    frameK x y z * frameK x y z = 1 := by
  have e : (x:ℂ)^2 + (y:ℂ)^2 + (z:ℂ)^2 = 1 := by exact_mod_cast hw
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frameK,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
    ring_nf <;> try rw [Complex.I_sq]
  all_goals first | ring1 | linear_combination e

private theorem spectral_scale (V : unitary (M 4 4)) (u : Fin 4 → ℝ) (a b : ℝ) :
    (a:ℂ) • (1 : M 4 4) + (b:ℂ) • spectralMat V u =
      spectralMat V (fun i => a + b*u i) := by
  have one : (1 : M 4 4) = spectralMat V (fun _ => 1) := by
    simp only [spectralMat, Complex.ofReal_one, diagonal_one, Matrix.mul_one]
    exact Eq.symm V.property.2
  have sm (c : ℝ) (d : Fin 4 → ℝ) : (c:ℂ) • spectralMat V d =
      (V : M 4 4) * ((c:ℂ) • Matrix.diagonal fun i => (d i:ℂ)) * (V : M 4 4)ᴴ := by
    rw [spectralMat,← Matrix.smul_mul,← Matrix.mul_smul]
  rw [one,sm,sm,← Matrix.add_mul,← Matrix.mul_add,spectralMat]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [h]

private theorem trace_col (A P : M 4 4) (i : Fin 4) :
    (P * letters4 A i).trace = 4 * (Aᴴ * P * A) i i := by
  rw [letters4,Matrix.mul_smul,trace_smul,smul_eq_mul,Matrix.mul_assoc]
  congr 1
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,colOuter,Matrix.of_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem witness_linear {q x y z : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1/2) (hw : x^2+y^2+z^2 = 1) :
    ∃ A P : M 4 4, (∀ i, (Aᴴ*A) i i = 1/4) ∧ IsStarProjection P ∧ P.rank = 2 ∧
      (∀ i, (P * letters4 A i).trace.re = 1-q) ∧
      (∃ V : unitary (M 4 4), Aᴴ*A = spectralMat V (spec q 0 0)) ∧
      (∃ a b : ℂ, A = a • (1:M 4 4) + b • frameK x y z) ∧
      ∀ j : Fin 3, overlap A 0 j.succ = (1-2*q)^2 * (![x,y,z] j)^2 := by
  let P := plusEffect (frameK x y z)
  have proj : IsStarProjection P := by
    obtain ⟨h,k⟩ := plusEffect_projector (frameK_herm _ _ _) (frameK_inv hw)
    exact ⟨k,h⟩
  have hd (i : Fin 4) : P i i = 1/2 := by
    fin_cases i <;> norm_num [P,plusEffect,frameK]
  have hr : P.rank = 2 := by
    have et : P.trace = 2 := by norm_num [Matrix.trace,hd]
    have h := projection_rank_trace proj
    rw [et] at h
    have eq : (P.rank : ℝ) = 2 := by simpa using h.symm
    exact_mod_cast eq
  obtain ⟨V,hV⟩ := Monitor.sorted_projector proj
  rw [hr] at hV
  let u := fun i : Fin 4 => if i.val < 2 then (1:ℝ) else 0
  change P = spectralMat V u at hV
  let t := spec q 0 0
  let r := fun i => Real.sqrt (t i)
  have nn (i) : 0 ≤ t i := by fin_cases i <;> simp [t,spec] <;> linarith
  have sq (i) : r i * r i = t i := Real.mul_self_sqrt (nn i)
  let A := spectralMat V r
  have gram : Aᴴ*A = spectralMat V t := by
    unfold A
    rw [(spectral_herm V r).eq,spectral_mul,funext sq]
  have g : Aᴴ*A = (↑(q/2) : ℂ) • (1 : M 4 4) + (↑((1-2*q)/2) : ℂ) • P := by
    rw [gram,hV,spectral_scale]
    congr 1
    funext i
    fin_cases i <;> norm_num [t,spec,u] <;> ring
  have top : Aᴴ*P*A = (↑((1-q)/2) : ℂ) • P := by
    unfold A
    rw [(spectral_herm V r).eq,hV,spectral_mul,spectral_mul]
    have e := spectral_scale V u 0 ((1-q)/2)
    simp only [Complex.ofReal_zero,zero_smul,zero_add] at e
    rw [e]
    congr 1
    funext i
    rw [mul_right_comm,sq]
    fin_cases i <;> norm_num [t,spec,u]
  refine ⟨A,P,?_,proj,hr,?_,⟨V,gram⟩,?_,?_⟩
  · intro i
    rw [g]
    simp [hd]
    ring
  · intro i
    rw [trace_col,top,Matrix.smul_apply,hd,smul_eq_mul]
    have h : 4 * ((↑((1-q)/2) : ℂ) * (1/2)) = ↑(1-q) := by push_cast; ring
    rw [h,Complex.ofReal_re]
  · let a := Real.sqrt (q/2)
    let b := Real.sqrt ((1-q)/2) - a
    have lin : A = (a:ℂ) • (1:M 4 4) + (b:ℂ) • P := by
      rw [hV,spectral_scale]
      unfold A
      congr 1
      funext i
      fin_cases i <;> simp [r,t,spec,u,a,b]
    refine ⟨(a:ℂ)+(b:ℂ)*(1/2),(b:ℂ)*(1/2),?_⟩
    rw [lin]
    unfold P plusEffect
    module
  · intro j
    have hp : P 0 j.succ = (↑(![x,y,z] j) : ℂ)/2 := by
      fin_cases j <;> norm_num [P,plusEffect,frameK] <;> ring
    have he : (Aᴴ*A) 0 j.succ = (↑((1-2*q)*(![x,y,z] j)/4) : ℂ) := by
      rw [g]
      simp [hp,Ne.symm (Fin.succ_ne_zero j)]
      ring
    rw [overlap,he,Complex.normSq_ofReal]
    ring

theorem witness {q x y z : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1/2) (hw : x^2+y^2+z^2 = 1) :
    ∃ A P : M 4 4, (∀ i, (Aᴴ*A) i i = 1/4) ∧ IsStarProjection P ∧ P.rank = 2 ∧
      (∀ i, (P * letters4 A i).trace.re = 1-q) ∧
      (∃ V : unitary (M 4 4), Aᴴ*A = spectralMat V (spec q 0 0)) ∧
      ∀ j : Fin 3, overlap A 0 j.succ = (1-2*q)^2 * (![x,y,z] j)^2 := by
  obtain ⟨A,P,h,g,r,c,s,_,t⟩ := witness_linear lo hi hw
  exact ⟨A,P,h,g,r,c,s,t⟩

end
end Birrell.Decode
