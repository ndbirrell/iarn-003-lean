module

public import Birrell.DecodeBase

@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1500000
namespace Decode
variable {A : M 4 4} {q a b : ℝ}

def pairD (j : Fin 3) : M 4 4 := Matrix.diagonal (fun i => (signD j i : ℂ))

theorem pair_factor (A : M 4 4) (j) :
    walsh (colOuter A A) j = A * pairD j * Aᴴ := by
  ext i k
  fin_cases j <;> simp [pairD,signD,walsh,colOuter,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

private theorem pair_symm (G : M 4 4) (h : G.IsHermitian) (i l) :
    G i l * G l i = (Complex.normSq (G i l) : ℂ) := by
  rw [← h.apply l i,Complex.star_def, Complex.mul_conj]

def pairT (G : M 4 4) (j : Fin 3) := (pairD j * (G * G)).trace.re

theorem pairT_expand (G : M 4 4) (h : G.IsHermitian) (j) :
    pairT G j = ∑ i, ∑ l, signD j i * Complex.normSq (G i l) := by
  simp only [pairT,pairD,Matrix.trace,diag_apply,Matrix.diagonal_mul]
  simp only [Matrix.mul_apply,Finset.mul_sum,Complex.re_sum,pair_symm G h]
  simp only [Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

theorem pair_sq (A : M 4 4) (j) :
    let B := walsh (colOuter A A) j
    let G := Aᴴ * A
    (B * B).trace.re = ∑ i, ∑ l, signD j i * signD j l * Complex.normSq (G i l) := by
  let G := Aᴴ*A
  have h := isHermitian_conjTranspose_mul_self A
  have e : ∀ i l, ((pairD j*G) i l * (pairD j*G) l i).re =
      signD j i * signD j l * Complex.normSq (G i l) := by
    intro i l
    simp only [pairD,Matrix.diagonal_mul]
    rw [mul_mul_mul_comm,pair_symm G h, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  dsimp only
  rw [pair_factor]
  have z : (A * pairD j * Aᴴ * (A * pairD j * Aᴴ)).trace =
      (pairD j*G*(pairD j*G)).trace := by
    rw [← Matrix.mul_assoc,trace_mul_comm _ Aᴴ]
    unfold G
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [z]
  rw [Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply, Matrix.mul_apply,Complex.re_sum]
  exact Finset.sum_congr rfl (fun k _ => e i k)

theorem pair_tr2 (G : M 4 4) (h : G.IsHermitian) :
    (G*G).trace.re = ∑ i, ∑ l, Complex.normSq (G i l) := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Complex.re_sum,pair_symm G h, Complex.ofReal_re]

private theorem pair_filter (j i l) (h : i ≠ l) (hjl : signD j i = signD j l)
    (k) : 1 + signD j i * signD j k =
      (if k=i then (2:ℝ) else 0) + (if k=l then 2 else 0) := by
  fin_cases j <;> fin_cases i <;> fin_cases l <;> simp [signD] at * <;>
    fin_cases k <;> norm_num [signD] <;> linarith

theorem pair_relate (hn : ∀ i, (Aᴴ*A) i i = 1/4) (j i l)
    (ne : i ≠ l) (hl : signD j i = signD j l) :
    let B := walsh (colOuter A A) j
    overlap A i l = 2 * (B * B).trace.re + 2 * ((Aᴴ*A)*(Aᴴ*A)).trace.re - 1 +
       4 * signD j i * pairT (Aᴴ*A) j := by
  let G := Aᴴ*A
  let g := fun a b => Complex.normSq (G a b)
  let s := signD j
  have h : G.IsHermitian := isHermitian_conjTranspose_mul_self _
  have sym (x y) : g x y = g y x := by
    apply Complex.ofReal_injective
    unfold g; rw [← pair_symm G h,← pair_symm G h,mul_comm]
  have di (x) : g x x = 1/16 := by norm_num [g,G,hn,Complex.normSq_div]
  have st : (∑ x, ∑ y, s y * g x y) = (∑ x, ∑ y, s x * g x y) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    rw [sym x y]
  have e : (∑ x, ∑ y, 2*(1+s i*s x)*(1+s i*s y)*g x y) =
      1 + 16*g i l := by
    unfold s
    simp only [pair_filter j i l ne hl,add_mul,mul_add,ite_mul,mul_ite,zero_mul,mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,↓reduceIte,
      di,sym l i]
    ring
  have sq : s i * s i = 1 := by unfold s; fin_cases j <;> fin_cases i <;> norm_num [signD]
  have eq (x y) : 2*(1+s i*s x)*(1+s i*s y)*g x y =
      2*(s x*s y*g x y) + 2*g x y + 2*s i*(s x*g x y) + 2*s i*(s y*g x y) := by
    linear_combination 2*s x*s y*g x y * sq
  simp only [eq,Finset.sum_add_distrib, ← Finset.mul_sum,st] at e
  dsimp only
  rw [pair_sq,pair_tr2 G h,pairT_expand G h]
  unfold g G s at e
  simp only [overlap,← Finset.mul_sum,G]
  linarith only [e]
end Decode
end
end Birrell
