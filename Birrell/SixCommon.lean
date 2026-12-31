module

public import Birrell.FiveAverage
public import Birrell.MonitorTheorem

@[expose] public section
set_option autoImplicit false
namespace Birrell.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {G : Game d} {π : Fin D → ℝ} {M V γ : ℝ}

/-- At an optimum one lottery simultaneously supplies both cost bounds
and the exact score. Keep actual costs, even when a budget has slack. -/
theorem optimal_lottery (G : Game d) (hd : D < d) (hp : Prior π)
    (hm : 0 ≤ M) (hv : 0 ≤ V) :
    ∃ (w : Fin (D+1) → ℝ) (y : Fin (D+1) → ℝ × ℝ), w ∈ weights (D+1) ∧
      y ∈ rankChoice G D ∧ (∑ t, w t * (y t).1) ≤ M ∧
      (∑ t, w t * missed π t) ≤ V ∧ (∑ t, w t * (y t).2) = optimum G π M V := by
  obtain ⟨m,v,hz,hM,hV⟩ := (monitor_maximum G hd hp hm hv).1
  obtain ⟨_,⟨w,hw,y,hy,rfl⟩,hs,ht,he⟩ := (component_reduction hd hp G).1 hz
  rw [combine_eq] at hs ht he
  exact ⟨w,y,hw,hy,hs.trans hM,ht.trans hV,he⟩

/-- The same score upper bound survives every feasible lottery. -/
theorem optimum_bound (G : Game d) (hd : D < d) (hp : Prior π)
    (hm : 0 ≤ M) (hv : 0 ≤ V) {B : ℝ}
    (h : ∀ (t : Fin (D+1)) (z : ℝ × ℝ), z ∈ rankPairs G (d-D+t.val) → z.2 ≤ B) :
    optimum G π M V ≤ B := by
  obtain ⟨w,y,hw,hy,_,_,he⟩ := optimal_lottery G hd hp hm hv
  rw [← he]
  apply le_trans (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (h t (y t) (hy t)) (hw.1 t))
  rw [← Finset.sum_mul,hw.2,one_mul]

theorem rank_le_one {k : ℕ} (hg : 0 ≤ γ) {z : ℝ × ℝ}
    (hz : z ∈ rankPairs (game d γ) k) : z.2 ≤ 1 := by
  have h : singleRank (game d γ) k ⊆ {z | z.2 ≤ 1} := by
    intro u hu
    obtain ⟨ρ,P,E,F,L,hρ,_,_,he,hl,rfl⟩ := singleRank_iff.mp hu
    exact (sub_le_self _ (mul_nonneg hg (loss_nonneg hρ hl))).trans (success_le_one hρ he)
  exact convexHull_min h ((convex_Iic (1:ℝ)).linear_preimage
    (LinearMap.snd ℝ ℝ ℝ)) hz

theorem optimum_le_one (hd : D < d) (hp : Prior π) (hg : 0 ≤ γ)
    (hm : 0 ≤ M) (hv : 0 ≤ V) : optimum (game d γ) π M V ≤ 1 :=
  optimum_bound _ hd hp hm hv fun _ _ hz => rank_le_one hg hz

def blend (x y t : ℝ) := (1-t)*x+t*y

theorem mix {m n u v p q t : ℝ} (hx : (m,u,p) ∈ observed G π)
    (hy : (n,v,q) ∈ observed G π) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (blend m n t,blend u v t,blend p q t) ∈ observed G π := by
  exact (convex_convexHull ℝ (singleTrial G π)) hx hy (sub_nonneg.mpr hi) lo (by ring)

theorem attainable {m v p : ℝ} (hd : D < d) (hp : Prior π)
    (hm : 0 ≤ M) (hv : 0 ≤ V)
    (h : (m,v,p) ∈ observed G π) (hc : m ≤ M) (he : v ≤ V) :
    p ≤ optimum G π M V :=
  (monitor_maximum G hd hp hm hv).2 ⟨m,v,h,hc,he⟩

/-- A linear ceiling and its cost consequence on the equality face
extend from single components to arbitrary shared mixtures. -/
theorem face {s : Set (ℝ × ℝ)} {B c : ℝ}
    (h : ∀ z ∈ s, z.2 ≤ B ∧ (z.2 = B → c ≤ z.1))
    {z : ℝ × ℝ} (hz : z ∈ convexHull ℝ s) :
    z.2 ≤ B ∧ (z.2 = B → c ≤ z.1) := by
  let K : Set (ℝ × ℝ) := {z | z.2 ≤ B ∧ (z.2 = B → c ≤ z.1)}
  have conv : Convex ℝ K := by
    intro x hx y hy r t hr ht hs
    change r*x.2+t*y.2 ≤ B ∧ (r*x.2+t*y.2 = B → c ≤ r*x.1+t*y.1)
    have ux := mul_le_mul_of_nonneg_left hx.1 hr
    have uy := mul_le_mul_of_nonneg_left hy.1 ht
    have hb : r*B+t*B=B := by rw [← add_mul,hs,one_mul]
    refine ⟨by linarith only [ux,uy,hb],?_⟩
    intro he
    have a : r*c ≤ r*x.1 := by
      rcases hr.eq_or_lt with e|l
      · rw [← e,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (hx.2 (mul_left_cancel₀ l.ne'
        (show r*x.2=r*B by linarith only [ux,uy,he,hb]))) hr
    have b : t*c ≤ t*y.1 := by
      rcases ht.eq_or_lt with e|l
      · rw [← e,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (hy.2 (mul_left_cancel₀ l.ne'
        (show t*y.2=t*B by linarith only [ux,uy,he,hb]))) ht
    have e := add_le_add a b
    rwa [← add_mul,hs,one_mul] at e
  exact convexHull_min (show s ⊆ K from fun z h' => h z h') conv hz

end
end Birrell.Six
