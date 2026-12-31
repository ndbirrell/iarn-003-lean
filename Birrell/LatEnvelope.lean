module

public import Birrell.LatRefine

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}
local notation "Mat" => M d d

/-- A single convex set treats affine bounds and the square-root law.
Its coordinates are cost and penalized score. -/
def under (a b c : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ x.2 ≤ a + b*Real.sqrt (x.1/3) + c*x.1}

private theorem root_mix {p q s t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s+t=1) :
    s*Real.sqrt (p/3)+t*Real.sqrt (q/3) ≤ Real.sqrt ((s*p+t*q)/3) := by
  have a := Real.sq_sqrt (show 0 ≤ p/3 by positivity)
  have b := Real.sq_sqrt (show 0 ≤ q/3 by positivity)
  apply Real.le_sqrt_of_sq_le
  linarith only [mul_nonneg (mul_nonneg hs ht)
    (sq_nonneg (Real.sqrt (p/3)-Real.sqrt (q/3))),
    congrArg (fun x => x*(s*(Real.sqrt (p/3))^2+t*(Real.sqrt (q/3))^2)) h,
    congrArg (fun x => s*x) a,congrArg (fun x => t*x) b]

theorem convex_under {a b c : ℝ} (hb : 0 ≤ b) : Convex ℝ (under a b c) := by
  rintro ⟨p,v⟩ ⟨h,u⟩ ⟨q,w⟩ ⟨k,z⟩ s t hs ht one
  change 0 ≤ p at h
  change 0 ≤ q at k
  change v ≤ a + b*Real.sqrt (p/3) + c*p at u
  change w ≤ a + b*Real.sqrt (q/3) + c*q at z
  change 0 ≤ s*p+t*q ∧ s*v+t*w ≤ a+b*Real.sqrt ((s*p+t*q)/3)+c*(s*p+t*q)
  refine ⟨by positivity,?_⟩
  linarith only [mul_le_mul_of_nonneg_left u hs,
    mul_le_mul_of_nonneg_left z ht,mul_le_mul_of_nonneg_left (root_mix h k hs ht one) hb,
    congrArg (fun x => a*x) one]

theorem rank_upper {γ a b c : ℝ} (hd : 2 ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (p : PureBound d γ (under a b c)) (x : ℝ) (hx : 0 ≤ x) :
    Phi (game d γ) 2 x ≤ a+b*Real.sqrt (x/3)+c*x := by
  obtain ⟨q,h,l⟩ := (rank_maximum (game d γ) (by norm_num : 0<2) hd hx).1
  have z := (lift_pure (convex_under hb) p h).2
  exact z.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right l (by norm_num))) hb))
    (mul_le_mul_of_nonneg_left l hc))

theorem rank_lower {γ x y : ℝ} (hd : 2 ≤ d) (hx : 0 ≤ x)
    (h : (x,y) ∈ singleRank (game d γ) 2) : y ≤ Phi (game d γ) 2 x :=
  (rank_maximum (game d γ) (by norm_num : 0<2) hd hx).2 ⟨x,subset_convexHull ℝ _ h,le_rfl⟩

end
end Birrell.Lat
