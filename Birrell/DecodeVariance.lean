module

public import Birrell.DecodeEnergy
public import Birrell.DecodeVarianceScalar
public import Birrell.DecodeFrame

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

set_option maxHeartbeats 1600000
variable {q a b : ℝ} {A : M 4 4}
def tau (q : ℝ) := spec q 0 0

theorem pop_total (he : A*Aᴴ = Matrix.diagonal fun k => (spec q a b k : ℂ)) :
    ∑ i, pop A i = 4*q := by
  have e (k) : ∑ i, Complex.normSq (A k i) = spec q a b k := by
    have h := congrArg (fun X : M 4 4 => X k k) he
    simpa [Matrix.mul_apply,Complex.star_def,Complex.mul_conj,← Complex.ofReal_sum] using h
  rw [show (∑ i, pop A i) = 4*((∑ i, Complex.normSq (A 2 i)) + ∑ i, Complex.normSq (A 3 i)) by
    simp [pop,← Finset.mul_sum,Finset.sum_add_distrib],e,e]
  simp [spec]; ring

theorem pop_nonneg (A : M 4 4) (i) : 0 ≤ pop A i := by
  unfold pop
  exact mul_nonneg (by norm_num) (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

private theorem profile (l : 0 < q) (r : q ≤ 1/2) (ha : WeightedFour A) (i) :
    q*(1-q) * (4*densityEnergy (tau q) (fun k => Complex.normSq (A k i))) =
      q*(1-pop A i)^2/2 + (1-q)*(pop A i)^2/2 + 2*q*(1-q)*pop A i*(1-pop A i) := by
  have a := ha i
  rw [Fin.sum_univ_four] at a
  let x := fun k => Complex.normSq (A k i)
  have e : x 0 = 1/4-x 1-x 2-x 3 := by unfold x; linarith
  have p : 0 < 1-q := by linarith
  have m (k l : Fin 4) : metric (tau q) k l =
      if k.val < 2 then (if l.val < 2 then 2/(1-q) else 4)
      else (if l.val < 2 then 4 else 2/q) := by
    fin_cases k <;> fin_cases l <;> norm_num [metric,tau,spec] <;>
      ring
  change q*(1-q)*(4*densityEnergy (tau q) x) = _
  simp [densityEnergy,Fin.sum_univ_four,m,e,pop,show Complex.normSq (A 2 i) = x 2 from rfl,
    show Complex.normSq (A 3 i) = x 3 from rfl]
  field_simp
  ring

private theorem cost_correction (l : 0 < q) (r : q ≤ 1/2) (ha : WeightedFour A) (j) :
    q*(1-q)*shiftCost (tau q) (walsh (colOuter A A) j)
      ((1-2*q)*(walsh (pop A) j/4)/2) =
    -(1-2*q)^2 * (walsh (pop A) j/4)^2 := by
  let M := walsh (colOuter A A) j
  let u := walsh (pop A) j/4
  have ht : M.trace = 0 := by
    have e (i) : (colOuter A A i).trace = 1/4 := letters4_trace (diag_weighted.mp ha) i
    unfold M
    fin_cases j <;> norm_num [walsh,trace_add,trace_sub,e]
  have b : (M 2 2).re + (M 3 3).re = u := by
    unfold M u
    fin_cases j <;> simp [walsh,colOuter,Complex.mul_conj,pop] <;> ring
  have h := congrArg Complex.re ht
  simp only [Matrix.trace,diag_apply,Fin.sum_univ_four,Complex.add_re,Complex.zero_re] at h
  have a : (M 0 0).re = -u - (M 1 1).re := by linarith
  have c : (M 2 2).re = u - (M 3 3).re := by linarith
  change q*(1-q)*shiftCost (tau q) M ((1-2*q)*u/2) = -(1-2*q)^2*u^2
  have p : 0 < 1-q := by linarith
  simp [shiftCost,Fin.sum_univ_four,tau,spec,a,c]
  field_simp
  ring

private theorem cost_total (t : Fin 4 → ℝ) (h : ∑ i, t i = 4*q) :
    4 * (∑ i, (q*(1-t i)^2/2 + (1-q)*(t i)^2/2 + 2*q*(1-q)*t i*(1-t i))) -
      4*(1-2*q)^2 * (∑ j, (walsh t j/4)^2) =
      8*q*(1-q)+32*(q*(1-q))^2+(1-2*q)^2*(∑ i, (t i-q)^2) := by
  simp [walsh,Fin.sum_univ_succ] at h ⊢
  rw [show t 3 = 4*q-t 0-t 1-t 2 by linarith]
  ring

theorem variance_estimate (ho : Ordered q a b) (lo : 0 < q)
    (he : A*Aᴴ = Matrix.diagonal fun k => (spec q a b k : ℂ)) (ha : WeightedFour A) :
    q*a^2+(1-q)*b^2 - (1-2*q)^2*variance A q ≤ q*(1-q)*gap A q := by
  have hi := ho.qh
  have p : 0 < 1-q := by linarith
  have ht (k) : 0 < tau q k := by fin_cases k <;> simp [tau,spec] <;> linarith
  have h := energy_all A _ (tau q) he (fun i => (ht i).le) (spec_sum q 0 0)
    (fun j => (1-2*q)*(walsh (pop A) j/4)/2) (fun _ k l h => by linarith [ht k,ht l])
  have c : q*(1-q)*(∑ k, (spec q a b k)^2 / tau q k) = q*(1-q)+q*a^2+(1-q)*b^2 := by
    simp [spec,tau,Fin.sum_univ_succ]
    field_simp
    ring
  have z := mul_le_mul_of_nonneg_left h (show 0 ≤ q*(1-q) by positivity)
  conv_rhs at z => rw [mul_add,mul_sub,c]; rhs; rw [Finset.mul_sum]
  simp_rw [cost_correction lo hi ha,← Finset.mul_sum] at z
  have v := cost_total (pop A) (pop_total he)
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => profile lo hi ha i)
  rw [← Finset.mul_sum,← Finset.mul_sum] at t
  rw [← t] at v
  unfold variance gap S
  linarith only [z,v]

end
end Birrell.Decode
