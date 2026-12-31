module

public import Birrell.DecodeBase

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

def pop (A : M 4 4) (i : Fin 4) := 4*(Complex.normSq (A 2 i)+Complex.normSq (A 3 i))
def variance (A : M 4 4) (q : ℝ) := (∑ i, (pop A i-q)^2)/4
def hiSlack (q a b x : ℝ) := q*a+(1-q)*b+2*a*b-(1-2*q+a-b)*(x-q)
def loSlack (q a b x : ℝ) := q*a+(1-q)*b-2*a*b+(1-2*q-a+b)*(x-q)

theorem slacks {a b q t r : ℝ} (ho : Ordered q a b)
    (hb : 2*(q-b)*r ≤ t) (hb' : t ≤ 2*(q+b)*r)
    (ha : 2*(1-q-a)*(1-r) ≤ 1-t) (ha' : 1-t ≤ 2*(1-q+a)*(1-r)) :
    0 ≤ hiSlack q a b t * loSlack q a b t := by
  obtain ⟨_,_,_,_,_,_⟩ := ho
  apply mul_nonneg
  · unfold hiSlack
    linarith only [mul_le_mul_of_nonneg_left hb' (by linarith : 0 ≤ 1-q+a),
      mul_le_mul_of_nonneg_left ha' (by linarith : 0 ≤ q+b)]
  · unfold loSlack
    linarith only [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1-q-a),
      mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ q-b)]

theorem variance_slack {t : Fin 4 → ℝ} {a b q : ℝ}
    (ht : ∑ i, t i = 4*q) (hz : ∀ i, 0 ≤ hiSlack q a b (t i) * loSlack q a b (t i)) :
    (a-b)^2 * ((∑ i, t i*(1-t i))/4) ≤
      q*a^2+(1-q)*b^2 - (1-2*q)^2*((∑ i, (t i-q)^2)/4) := by
  have h := Finset.sum_nonneg (s := Finset.univ) fun i _ => hz i
  simp only [Fin.sum_univ_four,hiSlack,loSlack] at h ht ⊢
  have key : t 3 = 4*q-t 0-t 1-t 2 := by linarith
  rw [key] at h ⊢
  linarith only [h,sq_nonneg (a*b)]

theorem splitting {q a b Δ : ℝ} (ho : Ordered q a b) (hg : 0 ≤ Δ)
    (hm : (1-2*q)^2*((5-6*(1-q))*a^2+(5-6*q)*b^2)+4*(a^2+b^2)^2 ≤
        ((1-2*q)^2+2*(a^2+b^2))*Δ)
    (lo : q < 1/5 → (a-b)^2 ≤ 5*Δ) :
    (a^2+b^2)/32 ≤ Δ := by
  have z : 0 ≤ a^2+b^2 := by positivity
  rcases z.eq_or_lt with h|h
  · linarith
  apply le_of_mul_le_mul_left _ (show 0 < 16*(1-2*q)^2+2*(a^2+b^2) by positivity)
  have e : (a^2+b^2)/2-15*Δ ≤ (5-6*(1-q))*a^2+(5-6*q)*b^2 ∨
      (a^2+b^2)/5 ≤ (5-6*(1-q))*a^2+(5-6*q)*b^2 := by
    rcases lt_or_ge q (1/5) with l|l
    · left
      linarith only [lo l,sq_nonneg (a-2*b),sq_nonneg b,
        mul_nonneg ho.q0 (sq_nonneg a),mul_nonneg (sub_nonneg.mpr l.le) (sq_nonneg b)]
    · right
      linarith only [mul_nonneg (sub_nonneg.mpr l) (sq_nonneg a),
        mul_nonneg (sub_nonneg.mpr ho.qh) (sq_nonneg b),sq_nonneg b]
  rcases e with f|f
  · linarith only [hm,mul_le_mul_of_nonneg_left f (sq_nonneg (1-2*q)),sq_nonneg (a^2+b^2)]
  · have w : 0 < (1-2*q)^2+2*(a^2+b^2) := by positivity
    have t : (a^2+b^2)/5 ≤ Δ := by
      apply le_of_mul_le_mul_left _ w
      linarith only [hm,mul_le_mul_of_nonneg_left f (sq_nonneg (1-2*q)),sq_nonneg (a^2+b^2)]
    exact mul_le_mul_of_nonneg_left (by linarith only [t,z]) (by positivity)

end
end Birrell.Decode
