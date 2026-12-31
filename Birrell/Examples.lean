module

public import Birrell

/-! Numerical implications of the formulas B7 and B8. These results do
not posit an exact optimiser or construct the two quantum realisations. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
noncomputable section

def equalOverlap (q : ℝ) :=
  1/2 + (1-q)/3 + Real.sqrt (q*((1-q)/3))

def isolated (q : ℝ) :=
  let v := 2*q-1/2
  3/4 + (1/8)*(-v + Real.sqrt (4+4*v-7*v^2))

/-- The two extreme equal-overlap questions have eigenvalues ±r and
±sqrt(qr). This is their conversion to success. -/
theorem B7_from_spectrum {p q r : ℝ} (hr : r = (1-q)/3)
    (he : p = 1/2 + (3*(2*r+2*Real.sqrt (q*r)))/6) :
    p = equalOverlap q := by
  rw [he, hr, equalOverlap]
  ring

/-- For each question the remaining pair of eigenvalues of 4M has
the specified sum and product. -/
theorem B8_from_spectrum {p q x y : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1/4)
    (sum : x+y = -(2*q-1/2))
    (prod : x*y = -(1-(2*q-1/2))*(1+2*(2*q-1/2)))
    (he : p = 1/2 + 3*((1+(1-(2*q-1/2))+|x|+|y|)/4)/6) :
    p = isolated q := by
  have sign : x*y ≤ 0 := by rw [prod, neg_mul]; nlinarith
  have rad : (|x|+|y|)^2 = 4+4*(2*q-1/2)-7*(2*q-1/2)^2 := by
    rw [add_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul, abs_of_nonpos sign]
    linarith only [congrArg (fun z : ℝ => z^2) sum, prod]
  rw [he, isolated]
  dsimp
  rw [← rad, Real.sqrt_sq (by positivity)]
  ring

/-- The four lower entries of the comparison table, read as rational
inequalities. Each follows from the indicated candidate formula. -/
theorem example_prices :
    89527837/100000000 ≤ equalOverlap (44/1000) - 19/20*(44/1000) ∧
    88884558/100000000 ≤ isolated (28735/1000000) - 9/8*(28735/1000000) ∧
    87926584/100000000 ≤ isolated (11811/1000000) - 13/8*(11811/1000000) ∧
    isolated 0 = 7/8 := by
  have h₀ := Real.sq_sqrt (show (0:ℝ) ≤ 1/4 by norm_num)
  have h₁ : Real.sqrt (1/4) = 1/2 := by nlinarith [Real.sqrt_nonneg (1/4)]
  refine ⟨?_,?_,?_,?_⟩
  · have h := Real.le_sqrt_of_sq_le
      (show (89527837/100000000 + 19/20*(44/1000) - 1/2 - (1-44/1000)/3 : ℝ)^2 ≤
        (44/1000)*((1-44/1000)/3) by norm_num)
    unfold equalOverlap
    linarith
  · let q : ℝ := 28735/1000000
    let v := 2*q-1/2
    have h := Real.le_sqrt_of_sq_le
      (show (8*(88884558/100000000 + 9/8*q - 3/4) + v)^2 ≤ 4+4*v-7*v^2
        by unfold v q; norm_num)
    unfold v q at h
    unfold isolated
    dsimp
    linarith only [h]
  · let q : ℝ := 11811/1000000
    let v := 2*q-1/2
    have h := Real.le_sqrt_of_sq_le
      (show (8*(87926584/100000000 + 13/8*q - 3/4) + v)^2 ≤ 4+4*v-7*v^2
        by unfold v q; norm_num)
    unfold v q at h
    unfold isolated
    dsimp
    linarith only [h]
  · norm_num [isolated, h₁]

/-- A uniform quadratic error estimate proves the right-hand first-order
expansion of (B8) without invoking differentiation at a boundary. -/
theorem B8_remainder {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    0 ≤ 7/8 + 5/2*q - isolated q ∧
    7/8 + 5/2*q - isolated q ≤ 128*q^2 := by
  let v := 2*q-1/2
  let y := Real.sqrt (4+4*v-7*v^2)
  have sign : 0 ≤ 4+4*v-7*v^2 := by
    unfold v
    nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]
  have h : y^2 = 4+4*v-7*v^2 := Real.sq_sqrt sign
  have hn : 0 ≤ y := Real.sqrt_nonneg _
  have prod : (1/2+22*q-y)*(1/2+22*q+y) = 512*q^2 := by
    unfold v at h
    linarith only [h]
  have hy : 0 ≤ 1/2+22*q-y :=
    nonneg_of_mul_nonneg_left (prod.symm ▸ (show 0 ≤ 512*q^2 by positivity)) (by positivity)
  change 0 ≤ 7/8 + 5/2*q - (3/4+1/8*(-v+y)) ∧
    7/8 + 5/2*q - (3/4+1/8*(-v+y)) ≤ 128*q^2
  have hmul := mul_nonneg hy (show 0 ≤ 22*q+y by positivity)
  unfold v
  constructor <;> linarith only [hy,hmul,prod]

/-- No smaller slope through 7/8 can dominate the B8 formula. -/
theorem necessary_slope (b : ℝ)
    (majorant : ∀ q : ℝ, 0 ≤ q → q ≤ 1/4 → isolated q ≤ 7/8+b*q) :
    5/2 ≤ b := by
  by_contra! h
  let q := min (1/4 : ℝ) ((5/2-b)/256)
  have lo : 0 < q := lt_min (by norm_num) (by linarith)
  have hi : q ≤ 1/4 := min_le_left _ _
  have strict : 128*q < 5/2-b := by
    have upper : q ≤ (5/2-b)/256 := min_le_right _ _
    linarith
  linarith only [mul_lt_mul_of_pos_right strict lo, majorant q lo.le hi,
    (B8_remainder lo.le hi).2]

end
end Birrell
