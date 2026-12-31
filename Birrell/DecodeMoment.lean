module

public import Birrell.DecodeEnergy
public import Birrell.DecodeFrame
public import Birrell.GramMoment

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {s : Fin 4 → ℝ}
theorem moment_bound (A : M 4 4) (V : unitary (M 4 4))
    (he : A*Aᴴ = Matrix.diagonal fun i => (s i : ℂ))
    (hn : ∀ k, 0 ≤ s k) (ht : ∑ k, s k = 1)
    (hw : ∀ k i, Complex.normSq (A k i) = coeff V i k * s k) (ha : WeightedFour A) :
    (∑ j, (bias A j)^2) ≤ 3 - 4*(∑ i, ∑ k, ∑ l, coeff V i k * coeff V i l * chiTerm s k l) := by
  have h := energy_all A s s he hn ht (fun _ => 0)
    (zero_entry A s s he hn (fun _ e => e))
  have ss : ∑ k, s k ^ 2 / s k = 1 := by
    rw [← ht]
    apply Finset.sum_congr rfl
    intro k _
    by_cases e : s k = 0
    · simp [e]
    · field_simp
  have total (i) : ∑ k, coeff V i k*s k = 1/4 := by simp_rw [← hw]; exact ha i
  have eq (k l) : metric s k l * (s k * s l) = (s k+s l)/2 - chiTerm s k l := by
    unfold metric chiTerm
    by_cases hz : s k+s l = 0
    · rw [hz]; norm_num
    field_simp; ring
  have step i k l : metric s k l * (Complex.normSq (A k i) * Complex.normSq (A l i)) =
      (coeff V i k*s k * coeff V i l + coeff V i l*s l * coeff V i k)/2 -
      coeff V i k * coeff V i l * chiTerm s k l := by
    rw [hw,hw]
    linear_combination (coeff V i k * coeff V i l) * eq k l
  have one i : densityEnergy s (fun k => Complex.normSq (A k i)) =
      1/4 - (∑ k, ∑ l, coeff V i k * coeff V i l * chiTerm s k l) := by
    simp only [densityEnergy,step,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.sum_mul,(coeff_sum V).1,total]
    ring
  simp only [one,ss,shiftCost,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,sub_zero,
    zero_div,Finset.sum_const_zero,add_zero,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith

theorem qmoment {q a b : ℝ} (A : M 4 4) (V : unitary (M 4 4))
    (he : A*Aᴴ = Matrix.diagonal fun i => (spec q a b i : ℂ))
    (hw : ∀ k i, Complex.normSq (A k i) = coeff V i k * spec q a b k)
    (ha : WeightedFour A) (ho : Ordered q a b) (hg : 0 ≤ gap A q) :
    (1-2*q)^2*((5-6*(1-q))*a^2+(5-6*q)*b^2)+4*(a^2+b^2)^2 ≤
        ((1-2*q)^2+2*(a^2+b^2))*gap A q := by
  have h := moment_bound A V he ho.nn (spec_sum q a b) hw ha
  apply moment ho (coeff V) (fun _ _ => Complex.normSq_nonneg _) (coeff_sum V).1
    (coeff_sum V).2 (fun i => by simp_rw [← hw]; exact ha i) hg
  unfold gap S
  linarith

end
end Birrell.Decode
