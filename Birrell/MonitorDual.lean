module

public import Birrell.MonitorMaxima

/-! Paper 2 Corollary 2. Exact nonnegative coefficient of the auxiliary error. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}

variable {G : Game d} {π : Fin D → ℝ}

variable {a b c : ℝ}

/-- A supporting line on the rank-k game is equivalent to the price
bound. In the reverse direction the fixed rank protocol is physical. -/
theorem price_le_iff (G : Game d) {k : ℕ} (lo : 0 < k) (hi : k ≤ d) (hb : 0 ≤ b) :
    price G k b ≤ a ↔ ∀ z ∈ rankPairs G k, z.2 ≤ a + b*z.1 := by
  have h := price_maximum G lo hi hb
  constructor
  · intro ha z hz
    have hq := rank_cost hz
    have hs : z.2 ≤ Phi G k z.1 := (rank_maximum G lo hi hq.1).2 ⟨z.1,hz,le_rfl⟩
    exact hs.trans (sub_le_iff_le_add.mp ((h.2 ⟨z.1,hq,rfl⟩).trans ha))
  · intro hs
    obtain ⟨x,hx,he⟩ := h.1
    obtain ⟨q,hq,hqx⟩ := (rank_maximum G lo hi hx.1).1
    rw [← he,sub_le_iff_le_add]
    exact (hs (q,_) hq).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hqx hb))

/-- Criterion for a valid affine inequality on every shared strategy. -/
theorem valid_iff (hd : D < d) (hp : Prior π) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Valid G π a b c ↔ ∀ t : Fin (D+1), price G (d-D+t.val) b ≤ a + c * missed π t := by
  constructor
  · intro h t
    apply (price_le_iff G (by omega) (by omega) hb).mpr
    intro z hz
    have hh := h (tag π t z) (tag_mem hd hp t hz)
    change z.2 ≤ a + b*z.1 + c*missed π t at hh
    linarith
  · intro h z hz
    obtain ⟨_,⟨w,hw,y,hy,rfl⟩,hm,hv,he⟩ := (component_reduction hd hp G).1 hz
    rw [combine_eq] at hm hv he
    change (∑ t, w t * (y t).1) ≤ z.1 at hm
    change (∑ t, w t * missed π t) ≤ z.2.1 at hv
    change (∑ t, w t * (y t).2) = z.2.2 at he
    have step (t : Fin (D+1)) :
        w t * (y t).2 ≤ w t * a + b*(w t*(y t).1) + c*(w t * missed π t) := by
      have ub := (price_le_iff G (k := d-D+t.val) (by omega) (by omega) hb).mp
        (h t) (y t) (hy t)
      linarith only [mul_le_mul_of_nonneg_left ub (hw.1 t)]
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => step t)
    rw [he,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hw.2,one_mul,
      ← Finset.mul_sum,← Finset.mul_sum] at sum
    exact sum.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hb))
      (mul_le_mul_of_nonneg_left hv hc))

/-- Paper 2 Corollary 2. Both the finite maximum over strictly higher
ranks and the least nonnegative valid coefficient are attained. -/
theorem corollary2 (G : Game d) (hd : D < d) (hp : Prior π) (hb : 0 ≤ b)
    (ha : price G (d-D) b ≤ a) :
    IsGreatest (ratios G π a b) (sharp G π a b) ∧
    IsLeast (coefficients G π a b) (sharp G π a b) := by
  have hm := ratio_maximum G hp a b
  have hn := sharp_nonneg G hp a b
  refine ⟨hm,⟨hn,(valid_iff hd hp hb hn).mpr ?_⟩,?_⟩
  · intro t
    by_cases ht : t = 0
    · subst t
      simpa [missed_zero] using ha
    have bound : max (price G (d-D+t.val) b - a) 0 / missed π t ≤ sharp G π a b :=
      hm.2 ⟨t,ht,rfl⟩
    have h := (le_max_left _ _).trans ((div_le_iff₀ (missed_pos hp ht)).mp bound)
    linarith
  · rintro c ⟨hc,hv⟩
    obtain ⟨t,ht,he⟩ := hm.1
    rw [← he]
    apply (div_le_iff₀ (missed_pos hp ht)).mpr
    have hu := (valid_iff hd hp hb hc).mp hv t
    exact max_le (by linarith) (mul_nonneg hc (missed_pos hp ht).le)

/-- The unpriced bottom rank explains why the intercept hypothesis
cannot be omitted. -/
theorem intercept_necessary (hd : D < d) (hp : Prior π) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hv : Valid G π a b c) : price G (d-D) b ≤ a := by
  simpa [missed_zero] using (valid_iff hd hp hb hc).mp hv 0

end
end Birrell.Monitor
