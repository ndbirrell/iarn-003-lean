module

public import Birrell.LatWitness

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


private theorem improves {z x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/200) :
    (u z * Real.sqrt (1-4*x/3) - 2*Real.sqrt (x/3))^2 ≤
      (1-rad z) - 4*u z*Real.sqrt (x/3) + 8*x := by
  let a := Real.sqrt (x/3)
  let t := Real.sqrt (1-4*x/3)
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have a2 : a^2 = x/3 := Real.sq_sqrt (by positivity)
  have a1 : a ≤ 1 := by nlinarith
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have t2 : t^2 = 1-4*x/3 := Real.sq_sqrt (by linarith)
  have t1 : t ≤ 1 := by nlinarith
  have b1 : rad z ≤ 1 := Real.sqrt_le_iff.mpr ⟨one_pos.le,by nlinarith⟩
  have b0 : 0 ≤ rad z := Real.sqrt_nonneg _
  have c2 : (u z)^2 = 1-rad z := Real.sq_sqrt (by linarith)
  have c0 : 0 ≤ u z := Real.sqrt_nonneg _
  have c1 : u z ≤ 1 := by nlinarith
  have k : u z * a * (1-t) ≤ 4*x/3 := by
    have d : u z * a ≤ 1 := by nlinarith
    have h := mul_le_mul_of_nonneg_right d (sub_nonneg.mpr t1)
    nlinarith
  change (u z*t-2*a)^2 ≤ (1-rad z)-4*u z*a+8*x
  rw [sub_sq,mul_pow,mul_pow]
  have l : u z ^ 2 * t ^ 2 ≤ 1-rad z :=
    (mul_le_of_le_one_right (sq_nonneg _) (by nlinarith : t^2 ≤ 1)).trans_eq c2
  linarith only [l,k,a2,hx]

/-- A rank-two point with the leading square-root gain and an explicit
one-sided linear error term. This uses a three-dimensional preparation. -/
theorem witness_floor {d : ℕ} (hd : 3 ≤ d) {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/200)
    (hz : 0 ≤ z) (hz' : z ≤ 1/3) {γ : ℝ} (hg : 0 < γ) :
    ∃ r : ℝ, (x,r) ∈ singleRank (game d γ) 2 ∧
      payoff γ z + 4*γ*u z*Real.sqrt (x/3) - (1/2+8*γ)*x ≤ r := by
  obtain ⟨ρ,P,E,F,L,g,p,rk,bits,null,cs,r,ms⟩ := witness hd hx hx' hz hz'
  refine ⟨paperSuccess ρ E F - γ * matchLoss ρ L,
    singleRank_iff.mpr ⟨ρ,P,E,F,L,g,p,rk,bits,null,by rw [cs]⟩,?_⟩
  rw [ms,payoff]
  linarith only [r,mul_le_mul_of_nonneg_left (improves (z:=z) hx hx') hg.le]

end
end Birrell.Lat
