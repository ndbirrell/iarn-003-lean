module

public import Birrell.DecodeBase
public import Mathlib.Algebra.QuadraticDiscriminant

/-! The second metric estimate in Paper 1 Appendix A, with a
division-free discriminant argument for the zero-variance case. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
noncomputable section

private def wt (w : Fin 4 → Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ k, ∑ l, w i k * w i l * f k l

private theorem marginal (w : Fin 4 → Fin 4 → ℝ) (hc : ∀ k, ∑ i, w i k = 1)
    (f : Fin 4 → ℝ) : (∑ i, ∑ k, w i k * f k) = ∑ k, f k := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hc, one_mul]

private theorem wt_split (w : Fin 4 → Fin 4 → ℝ) (hr : ∀ i, ∑ k, w i k = 1)
    (hc : ∀ k, ∑ i, w i k = 1) (s : Fin 4 → ℝ)
    (hm : ∀ i, ∑ k, w i k * s k = 1/4)
    (f g : Fin 4 → ℝ) :
    wt w (fun k l => f k + f l - (g k*s l + s k*g l)) =
      2*(∑ k, f k) - (∑ k, g k)/2 := by
  have row (i : Fin 4) :
      (∑ k, ∑ l, w i k * w i l * (f k + f l - (g k*s l + s k*g l))) =
        2*(∑ k, w i k * f k) - (∑ k, w i k * g k)/2 := by
    have part (k) : (∑ l, w i k * w i l * (f k + f l - (g k*s l + s k*g l))) =
        w i k * f k + w i k * (∑ l, w i l*f l) -
        (w i k*g k*(1/4) + w i k*s k*(∑ l, w i l*g l)) := by
      conv_rhs =>
        lhs; lhs; rw [← mul_one (w i k * f k), ← hr i]
      rw [← hm i]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [part]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hr, hm]
    ring
  unfold wt
  simp_rw [row]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, marginal w hc f, marginal w hc g]

private theorem wt_moments (w : Fin 4 → Fin 4 → ℝ) (hr : ∀ i, ∑ k, w i k = 1)
    (hc : ∀ k, ∑ i, w i k = 1) (s : Fin 4 → ℝ)
    (hm : ∀ i, ∑ k, w i k * s k = 1/4) (ht : ∑ k, s k = 1) :
    wt w (fun k l => (s k - s l)^2) = 2*((∑ k, (s k)^2)-1/4) ∧
    wt w (fun k l => (s k - s l)^2 * (s k + s l)) =
      2*((∑ k, (s k)^3) - (∑ k, (s k)^2)/4) := by
  constructor
  · have h := wt_split w hr hc s hm (fun k => (s k)^2) s
    rw [ht] at h
    rw [show (fun k l => (s k - s l)^2) =
      (fun k l => (s k)^2 + (s l)^2 - (s k*s l + s k*s l)) by funext k l; ring,h]
    ring
  · have h := wt_split w hr hc s hm (fun k => (s k)^3) (fun k => (s k)^2)
    rw [show (fun k l => (s k - s l)^2 * (s k + s l)) =
      (fun k l => (s k)^3 + (s l)^3 - ((s k)^2*s l + s k*(s l)^2)) by funext k l; ring,h]
    ring

private theorem wt_le (w : Fin 4 → Fin 4 → ℝ) (hn : ∀ i k, 0 ≤ w i k)
    {f g : Fin 4 → Fin 4 → ℝ} (h : ∀ k l, f k l ≤ g k l) : wt w f ≤ wt w g := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    Finset.sum_le_sum fun l _ => ?_
  exact mul_le_mul_of_nonneg_left (h k l) (mul_nonneg (hn i k) (hn i l))

private theorem wt_cauchy (w : Fin 4 → Fin 4 → ℝ) (hn : ∀ i k, 0 ≤ w i k)
    (s : Fin 4 → ℝ) (hs : ∀ k, 0 ≤ s k)
    (A B : ℝ) (ha : wt w (fun k l => (s k-s l)^2) = 2*A)
    (hb : wt w (fun k l => (s k-s l)^2*(s k+s l)) = 2*B) :
    A^2 ≤ wt w (chiTerm s) * B := by
  have quad (t : ℝ) : B*(t*t)+(-2*A)*t+wt w (chiTerm s) ≥ 0 := by
    have step (k l : Fin 4) :
        (s k-s l)^2*t - (s k-s l)^2*(s k+s l)*(t*t/2) ≤ chiTerm s k l := by
      unfold chiTerm
      rcases (add_nonneg (hs k) (hs l)).eq_or_lt with h|h
      · rw [show s k = 0 by linarith [hs k,hs l], show s l = 0 by linarith [hs k,hs l]]
        norm_num
      · rw [le_div_iff₀ (by positivity)]
        linarith only [sq_nonneg ((s k - s l) * (1 - t * (s k + s l)))]
    have bound := wt_le w hn (f := fun k l => (s k-s l)^2*t - (s k-s l)^2*(s k+s l)*(t*t/2))
      (g := chiTerm s) step
    have form : wt w (fun k l => (s k-s l)^2*t - (s k-s l)^2*(s k+s l)*(t*t/2)) =
        wt w (fun k l => (s k-s l)^2)*t -
        wt w (fun k l => (s k-s l)^2*(s k+s l))*(t*t/2) := by
      unfold wt
      simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by ring
    rw [form, ha, hb] at bound
    linarith
  have h := discrim_le_zero quad
  unfold discrim at h
  linarith

/-- Spectral moment estimate for the splittings of the two eigenvalue pairs. -/
theorem moment {q a b Δ : ℝ} (ho : Ordered q a b)
    (w : Fin 4 → Fin 4 → ℝ) (hn : ∀ i k, 0 ≤ w i k)
    (hr : ∀ i, ∑ k, w i k = 1) (hc : ∀ k, ∑ i, w i k = 1)
    (hm : ∀ i, ∑ k, w i k * spec q a b k = 1/4) (hg : 0 ≤ Δ)
    (h : 4*(∑ i, ∑ k, ∑ l, w i k * w i l * chiTerm (spec q a b) k l) - 2*(1-2*q)^2 ≤ Δ) :
    (1-2*q)^2*((5-6*(1-q))*a^2 + (5-6*q)*b^2)+4*(a^2+b^2)^2 ≤
      ((1-2*q)^2+2*(a^2+b^2))*Δ := by
  let s := spec q a b
  have hs (k) : 0 ≤ s k := by
    fin_cases k <;> simp [s,spec] <;> linarith [ho.q0,ho.qh,ho.a0,ho.b0,ho.bq,ho.ab]
  have ht : ∑ k, s k = 1 := by simp [s,spec,Fin.sum_univ_succ]; ring
  let A := (∑ k, (s k)^2)-1/4
  let B := (∑ k, (s k)^3)-(∑ k, (s k)^2)/4
  obtain ⟨ha,hb⟩ := wt_moments w hr hc s hm ht
  have hBA : B ≤ A := by
    have e : wt w (fun k l => (s k - s l)^2*(s k + s l)) ≤
        wt w (fun k l => (s k - s l)^2) := by
      apply wt_le w hn
      intro k l
      by_cases kl : k = l
      · simp [kl]
      have small := Finset.sum_le_sum_of_subset_of_nonneg (f := s)
        (Finset.subset_univ ({k,l} : Finset (Fin 4))) (fun i _ _ => hs i)
      rw [ht] at small
      have bound : s k + s l ≤ 1 := by simpa [kl] using small
      exact mul_le_of_le_one_right (sq_nonneg _) bound
    rw [ha,hb] at e
    unfold A B
    linarith
  have hB : 0 ≤ B := by
    have nn : 0 ≤ wt w (fun k l => (s k - s l)^2*(s k + s l)) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
        Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (hn i k) (hn i l))
          (mul_nonneg (sq_nonneg _) (add_nonneg (hs k) (hs l)))
    rw [hb] at nn
    unfold B
    linarith
  have cs := wt_cauchy w hn s hs A B ha hb
  change 4 * wt w (chiTerm s) - 2*(1-2*q)^2 ≤ Δ at h
  have key : 16*A^2 - 8*(1-2*q)^2*B ≤ 4*A*Δ := by
    linarith only [cs, mul_le_mul_of_nonneg_right h hB, mul_le_mul_of_nonneg_right hBA hg]
  have ae : 4*A = (1-2*q)^2 + 2*(a^2+b^2) := by
    simp [A,s,spec,Fin.sum_univ_succ]
    ring
  have be : 16*A^2 - 8*(1-2*q)^2*B =
      (1-2*q)^2*((5-6*(1-q))*a^2 + (5-6*q)*b^2)+4*(a^2+b^2)^2 := by
    simp [A,B,s,spec,Fin.sum_univ_succ]
    ring
  rwa [be,ae] at key

end
end Birrell.Decode
