module

public import Birrell.PairBoundData
public import Birrell.PairBoundSpec

@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1500000

namespace Decode
variable {q a b : ℝ} {A : M 4 4}

private theorem pair_poly (G : M 4 4) (o : Ordered q a b)
    (hn : ∀ i, G i i = 1/4) (V : unitary (M 4 4)) (he : G = spectralMat V (spec q a b)) (j) :
    |pairT G j| ≤ (1-2*q)*(a+b)/2 := by
  let d := 1-2*q
  let p := 1-q
  let s := spec q a b
  let t := fun i => s i*s i - s i/2 + p*q/4
  have h : (pairD j).IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    simp [IsSelfAdjoint]
  have e : pairD j * pairD j = 1 := by
    rw [pairD,diagonal_mul_diagonal]
    have hx : (fun i => (↑(signD j i) : ℂ) * ↑(signD j i)) = (fun _ => (1:ℂ)) := by
      funext i; fin_cases j <;> fin_cases i <;> norm_num [signD]
    rw [hx,diagonal_one]
  let w := fun i => (((V : M 4 4)ᴴ * pairD j * V) i i).re
  have hw : ∀ i, |w i| ≤ 1 := (reflection_observable h e).bounded V
  have z0 : ∑ i, w i = 0 := by
    have tr : (pairD j).trace = 0 := by
      fin_cases j <;> norm_num [pairD,trace_diagonal,Fin.sum_univ_succ,signD]
    have hw' : ((V : M 4 4)ᴴ * pairD j * V).trace = 0 := by
      rw [trace_mul_comm _ (V : M 4 4),← Matrix.mul_assoc,
        show (V : M 4 4) * (V : M 4 4)ᴴ = 1 from V.property.2,Matrix.one_mul,tr]
    simpa [w,trace,Complex.re_sum] using congrArg Complex.re hw'
  have z : ∑ i, w i * s i = 0 := by
    have eq : (pairD j * G).trace.re = 0 := by
      fin_cases j <;> norm_num [pairD,trace,Fin.sum_univ_succ,hn,signD]
    rw [he,spectral_pairing] at eq
    exact eq
  have id : pairT G j = ∑ i, w i * t i := by
    rw [pairT,he,spectral_mul,spectral_pairing]
    simp only [t,mul_add,mul_sub, ← mul_div_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.sum_mul,z,z0]
    simp [s,w]
  rw [id]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ => (abs_mul (w i) (t i)).trans_le
    (by simpa using mul_le_mul_of_nonneg_right (hw i) (abs_nonneg (t i)) : _ ≤ |t i|)))
  have e0 : t 0 = (a^2+d*a)/4 := by simp [t,s,spec,d,p];ring
  have e1 : t 1 = (a^2-d*a)/4 := by simp [t,s,spec,d,p];ring
  have e2 : t 2 = (b^2-d*b)/4 := by simp [t,s,spec,d,p];ring
  have e3 : t 3 = (b^2+d*b)/4 := by simp [t,s,spec,d,p];ring
  have da := mul_le_mul_of_nonneg_right (show a ≤ d by unfold d; linarith [o.ab,o.b0]) o.a0
  have db := mul_le_mul_of_nonneg_right (show b ≤ d by unfold d; linarith [o.ab,o.a0]) o.b0
  rw [Fin.sum_univ_four,e0,e1,e2,e3,abs_of_nonneg (by nlinarith : 0 ≤ (a^2+d*a)/4),
    abs_of_nonpos (by nlinarith : (a^2-d*a)/4 ≤ 0),abs_of_nonpos (by nlinarith : (b^2-d*b)/4 ≤ 0),
    abs_of_nonneg (by nlinarith : 0 ≤ (b^2+d*b)/4)]
  unfold d
  exact le_of_eq (by ring)

theorem pair_recovery {A : M 4 4} {q a b : ℝ} (ho : Ordered q a b)
    (hn : ∀ i, (Aᴴ*A) i i = 1/4) (V : unitary (M 4 4))
    (he : Aᴴ*A = spectralMat V (spec q a b)) (hg : 0 ≤ gap A q)
    (hs : ∀ j, ∃ W, BalancedSign (walsh (colOuter A A) j) W) :
    (∀ j i l, i ≠ l → signD j i = signD j l →
      |overlap A i l + 4*(1-q)*q - (bias A j)^2| ≤ 11*(1-2*q)*Real.sqrt (a^2+b^2)) ∧
    (a = 0 → b = 0 → gap A q = 0) := by
  let G := Aᴴ*A
  let B := walsh (colOuter A A)
  let d := 1-2*q
  let t := Real.sqrt (a^2+b^2)
  let m := a^2+b^2
  let r := fun j => 4*(1-q)*q + (2*(B j * B j).trace.re + 2*(G*G).trace.re - 1) - (bias A j)^2
  have htr : (G*G).trace.re = ((1-q)^2+q^2+m)/2 := by
    unfold G
    rw [he,spectral_mul,spectral_trace,Complex.ofReal_re]
    simp [spec,m,Fin.sum_univ_succ]
    ring
  have sum : (∑ j, r j) = 2*m + gap A q := by
    have norm (i) : sqF (colOuter A A i) = 1/16 := by
      have z : (∑ k, Complex.normSq (A k i)) = 1/4 := by
        have w := letters4_trace hn i
        rw [colOuter_trace] at w
        apply Complex.ofReal_injective
        rw [w]
        norm_num
      rw [colOuter_sqF,z]
      norm_num
    have sq (j) : sqF (B j) = (B j*B j).trace.re := by
      obtain ⟨W,h⟩ := hs j
      obtain ⟨U,c,_,e,_⟩ := h.basis
      have hh : (B j).IsHermitian := by unfold B;rw [e];exact spectral_herm _ _
      rw [sqF,Birrell.hs,hh.eq]
    have aux : sqF (A*Aᴴ) = (G*G).trace.re := by
      rw [sqF,Birrell.hs,(isHermitian_mul_conjTranspose_self A).eq]
      unfold G
      rw [Matrix.mul_assoc A, trace_mul_comm A]
      simp only [Matrix.mul_assoc]
    have hz := walsh_parseval (colOuter A A)
    rw [sum_colOuter,aux] at hz
    change ∑ j, sqF (B j) = _ at hz
    simp only [sq,norm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hz
    simp only [r,Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,gap,S]
    push_cast at *
    linarith only [hz,htr]
  have up (j) : r j ≤ m + 4*d*t := by
    have ed : (B j).det = (Aᴴ*A).det := by
      unfold B
      rw [pair_factor,det_mul,det_mul,det_mul]
      have k : (pairD j).det = 1 := by
        fin_cases j <;> norm_num [pairD,signD,det_diagonal,Fin.prod_univ_succ]
      rw [k,mul_one,mul_comm]
    have l : 2 * (B j * B j).trace.re + 8 * Real.sqrt (B j).det.re ≤ bias A j ^ 2 := pair_det_lower hn j
    rw [ed,he] at l
    have loss : 2*(1-q)*q - 8*Real.sqrt (spectralMat V (spec q a b)).det.re ≤ 4*d*t := pair_loss ho V
    unfold r
    linarith only [l,htr,loss]
  constructor
  · intro j i l hne hl
    have low : -8*d*t ≤ r j := by
      rw [Fin.sum_univ_three] at sum
      fin_cases j <;> norm_num <;> linarith only [sum,up 0,up 1,up 2,hg]
    have di : 0 ≤ d := by unfold d;linarith [ho.qh]
    have tr : |4*signD j i * pairT G j| ≤ 3*d*t := by
      have si : |signD j i| = 1 := by fin_cases j <;> fin_cases i <;> norm_num [signD]
      rw [abs_mul,abs_mul,si,abs_of_pos (by norm_num : (0:ℝ)<4)]
      have u : 2*(a+b) ≤ 3*t := (pair_splits ho).2
      have p : |pairT G j| ≤ d*(a+b)/2 := pair_poly G ho hn V he j
      linarith only [p,mul_le_mul_of_nonneg_left u di]
    have z : m ≤ d*t := (pair_splits ho).1
    have e : overlap A i l + 4*(1-q)*q - (bias A j)^2 = r j + 4*signD j i * pairT G j := by
      rw [pair_relate hn j i l hne hl]
      unfold r B G
      ring
    rw [e]
    change |r j + _| ≤ 11*d*t
    have n : 0 ≤ d*t := mul_nonneg di (Real.sqrt_nonneg _)
    rw [abs_le] at tr ⊢
    constructor <;> linarith only [tr.1,tr.2,n,z,low,up j]
  · intro ha hb
    rw [Fin.sum_univ_three] at sum
    have h0 : m = 0 := by simp [m,ha,hb]
    have h1 : t = 0 := by simp [t,ha,hb]
    have e (j) := up j
    simp only [h0,h1,mul_zero,add_zero] at e
    linarith only [sum,h0,hg,e 0,e 1,e 2]
end Decode
end
end Birrell
