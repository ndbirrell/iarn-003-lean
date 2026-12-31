module

public import Birrell.PairBoundDet

@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1500000

namespace Decode
variable {q a b : ℝ}

theorem pair_splits (o : Ordered q a b) :
    a^2+b^2 ≤ (1-2*q)*Real.sqrt (a^2+b^2) ∧
    2*(a+b) ≤ 3*Real.sqrt (a^2+b^2) := by
  have h := Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity)
  have u : Real.sqrt (a^2+b^2) ≤ a+b := by nlinarith [mul_nonneg o.a0 o.b0,o.a0,o.b0]
  have v := mul_le_mul_of_nonneg_right (u.trans o.ab) (Real.sqrt_nonneg (a^2+b^2))
  constructor <;> nlinarith [sq_nonneg (a-b),Real.sqrt_nonneg (a^2+b^2)]

theorem pair_loss (o : Ordered q a b) (V : unitary (M 4 4)) :
    2*(1-q)*q - 8*Real.sqrt (spectralMat V (spec q a b)).det.re ≤
      4*(1-2*q)*Real.sqrt (a^2+b^2) := by
  let d := 1-2*q
  let p := 1-q
  let t := Real.sqrt (a^2+b^2)
  have hd : 0 ≤ d := by unfold d; linarith [o.qh]
  have hp : 0 < p := by unfold p; linarith [o.qh]
  have hq := o.q0
  have a0 := o.a0
  have b0 := o.b0
  have ad : a ≤ d := by unfold d; linarith [o.ab]
  have bd : b ≤ d := by unfold d; linarith [o.ab]
  have bq := o.bq
  have ap : a ≤ p := by unfold p; unfold d at ad; linarith
  have at' : a ≤ t := by unfold t; nlinarith [Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity),Real.sqrt_nonneg (a^2+b^2),sq_nonneg b]
  have bt : b ≤ t := by unfold t; nlinarith [Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity),Real.sqrt_nonneg (a^2+b^2),sq_nonneg a]
  rw [pair_spec_det,Complex.ofReal_re]
  let x := p*q-2*d*t
  suffices x ≤ 4 * Real.sqrt (∏ i, spec q a b i) by
    unfold x p d t at this
    linarith
  by_cases hx : x ≤ 0
  · exact hx.trans (by positivity)
  have pos := lt_of_not_ge hx
  have pq : 0 < p*q := by
    unfold x at pos
    have : 0 ≤ 2*d*t := by unfold t; positivity
    linarith
  have qa : q*a*a ≤ 2*d*t*p := by
    have h1 := mul_le_mul ad at' a0 hd
    have h2 : 0 ≤ d*t := by unfold t; positivity
    nlinarith only [mul_le_mul (show q ≤ p by unfold p; linarith [o.qh]) (show a*a ≤ 2*d*t by linarith) (mul_self_nonneg _) (by nlinarith)]
  have pb : p*b*b ≤ 2*d*t*q := by
    have h : p*b = q*b + d*b := by unfold p d; ring
    have h' := mul_le_mul bd bt b0 hd
    nlinarith only [mul_le_mul_of_nonneg_right h' hq,
      mul_le_mul_of_nonneg_right (mul_le_mul bd bt b0 hd) hq,
      mul_le_mul (mul_le_mul_of_nonneg_left bt hd) bq b0 (by nlinarith),
      congrArg (fun y => y*b) h]
  have ma : x*p ≤ q*(p^2-a^2) := by
    unfold x
    nlinarith only [qa]
  have mb : x*q ≤ p*(q^2-b^2) := by
    unfold x
    nlinarith only [pb]
  have le := mul_le_mul ma mb (by positivity) ((show 0 ≤ x*p by positivity).trans ma)
  have e : x^2 ≤ 16*(∏ i, spec q a b i) := by
    apply le_of_mul_le_mul_right _ pq
    simp [Fin.prod_univ_succ,spec]
    unfold p at le ⊢
    linarith only [le]
  rw [← div_le_iff₀' (by norm_num : (0:ℝ)<4)]
  apply Real.le_sqrt_of_sq_le
  linarith only [e]
end Decode
end
end Birrell
