module

public import Birrell.DecodeVariance
public import Birrell.DecodeMoment

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {A : M 4 4} {q a b : ℝ}

private theorem at_zero (a : ℝ)
    (he : A*Aᴴ = Matrix.diagonal fun k => (spec 0 a 0 k : ℂ))
    (ha : WeightedFour A) : a^2 ≤ gap A 0 := by
  have t (k) : 0 ≤ tau 0 k := by fin_cases k <;> norm_num [tau,spec]
  have h := energy_all A _ (tau 0) he t (spec_sum 0 0 0) (fun _ => 0)
    (zero_entry A _ _ he t (by intro i; fin_cases i <;> norm_num [tau,spec]))
  have z i : pop A i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => pop_nonneg A j)).mp
      (by simpa using pop_total he) i (Finset.mem_univ _)
  have step i : densityEnergy (tau 0) (fun k => Complex.normSq (A k i)) = 1/8 := by
    have m := z i
    have l := ha i
    rw [Fin.sum_univ_four] at l
    unfold pop at m
    have u : Complex.normSq (A 2 i) = 0 := by
      linarith [Complex.normSq_nonneg (A 2 i),Complex.normSq_nonneg (A 3 i)]
    have v : Complex.normSq (A 3 i) = 0 := by linarith
    have w : Complex.normSq (A 0 i) = 1/4 - Complex.normSq (A 1 i) := by linarith
    norm_num [densityEnergy,metric,tau,spec,Fin.sum_univ_four,u,v,w]
    ring
  simp only [step,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have e : ∑ k, (spec 0 a 0 k)^2 / tau 0 k = 1+a^2 := by
    norm_num [Fin.sum_univ_four,tau,spec]; ring
  rw [e] at h
  simp [shiftCost] at h
  unfold gap S; linarith

theorem frame_split {V : unitary (M 4 4)}
    (ho : Ordered q a b) (ha : WeightedFour A)
    (he : A*Aᴴ = Matrix.diagonal fun k => (spec q a b k : ℂ))
    (hw : ∀ k i, Complex.normSq (A k i) = coeff V i k * spec q a b k) :
    (a^2+b^2)/32 ≤ gap A q := by
  rcases ho.q0.eq_or_lt with e|l
  · subst q
    have b0 := le_antisymm ho.bq ho.b0
    subst b
    nlinarith [at_zero a he ha]
  have h (i) : 0 ≤ hiSlack q a b (pop A i) * loSlack q a b (pop A i) := by
    let w := coeff V i
    have n (k) : 0 ≤ w k := Complex.normSq_nonneg _
    have u : ∑ k, w k = 1 := (coeff_sum V).1 i
    have g := ha i
    rw [Fin.sum_univ_four] at u
    have t : pop A i = 2*((q+b)*w 2 + (q-b)*w 3) := by
      simp [pop,hw,spec,w]; ring
    have s : 1-pop A i = 2*((1-q+a)*w 0 + (1-q-a)*w 1) := by
      rw [t]
      unfold w; simp [Fin.sum_univ_succ,hw,spec] at g
      linarith
    have z : 1-(w 2+w 3) = w 0+w 1 := by linarith
    apply slacks (r := w 2+w 3) ho
    · rw [t]; nlinarith [mul_nonneg ho.b0 (n 2)]
    · rw [t]; nlinarith [mul_nonneg ho.b0 (n 3)]
    · rw [s,z]; nlinarith [mul_nonneg ho.a0 (n 0)]
    · rw [s,z]; nlinarith [mul_nonneg ho.a0 (n 1)]
  have ht := pop_total he
  have lower := (variance_slack ht h).trans (variance_estimate ho l he ha)
  have lo (i) : 0 ≤ pop A i := pop_nonneg _ _
  have hi (i) : pop A i ≤ 1 := by
    have m := ha i
    rw [Fin.sum_univ_four] at m
    unfold pop
    linarith [Complex.normSq_nonneg (A 0 i),Complex.normSq_nonneg (A 1 i)]
  have tot := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => mul_nonneg (lo i) (sub_nonneg.mpr (hi i)))
  have hg : 0 ≤ gap A q := nonneg_of_mul_nonneg_right
    ((show 0 ≤ (a-b)^2 * ((∑ i, pop A i*(1-pop A i))/4) by positivity).trans lower)
      (mul_pos l (by linarith [ho.qh]))
  apply splitting ho hg (qmoment A V he hw ha ho hg)
  intro sm
  have small : q/5 ≤ (∑ i, pop A i*(1-pop A i))/4 := by
    have e := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (show 1/5 ≤ 1-pop A i by
        linarith [Finset.single_le_sum (fun j _ => lo j) (Finset.mem_univ i)]) (lo i)
    rw [← Finset.sum_mul,ht] at e
    linarith
  apply le_of_mul_le_mul_left _ l
  linarith only [lower,mul_le_mul_of_nonneg_left small (sq_nonneg (a-b)),
    mul_nonneg (sq_nonneg q) hg]

end
end Birrell.Decode
