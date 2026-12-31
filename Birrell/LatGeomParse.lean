module

public import Birrell.LatGeomCov
public import Birrell.LatGeomScalar

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open scoped ComplexConjugate
noncomputable section


section
variable {z w : ℝ} {y : ℂ} {s : Fin 3 → ℂ}
private def center (z w : ℝ) (d : ℂ) := ((w-z)^2 + 4*(1-z^2) + Complex.normSq d)/16

private theorem key_eq (w : ℝ) (y : ℂ) (hs : ∀ i, z^2 + Complex.normSq (s i) = 1)
    (i : Fin 3) :
    let d := y - ∑ i,s i
    key z w y s i = center z w d + ip (s i) d / 4 := by
  intro d
  unfold key
  rw [add_sub_assoc]
  change ((w-z)^2 + Complex.normSq (2*s i + d))/16 = _
  have e := hs i
  simp [center,ip,Complex.mul_re,Complex.normSq_apply] at e ⊢
  linear_combination e/4

private theorem key_sum (w : ℝ) (y : ℂ) (hs : ∀ i, z^2 + Complex.normSq (s i) = 1) :
    let x := ∑ i, s i
    let d := y - x
    ∑ i, key z w y s i = 3*center z w d + ip x d/4 := by
  intro x d
  rw [Fin.sum_univ_three,key_eq w y hs,key_eq w y hs,key_eq w y hs]
  change center z w d + ip (s 0) d/4 + (center z w d + ip (s 1) d/4) +
    (center z w d + ip (s 2) d/4) = _
  have e : ip x d = ip (s 0) d + ip (s 1) d + ip (s 2) d := by
    simp [x,Fin.sum_univ_three,ip,add_mul]
  rw [e];ring

/-- Parseval's identity for the three squared Walsh biases in the latitude coordinates. -/
theorem parse (hw : w^2 + Complex.normSq y = 1)
    (hs : ∀ i, z^2 + Complex.normSq (s i) = 1) :
    ∑ i, key z w y s i = 1 - ((3*z+w)^2 + Complex.normSq ((∑ i,s i)+y))/16 := by
  rw [key_sum w y hs]
  generalize ∑ i, s i = x
  simp [center,ip,Complex.normSq_apply,Complex.mul_re] at hw ⊢
  linear_combination hw/4

theorem dispersion (w : ℝ) (y : ℂ) (hs : ∀ i, z^2 + Complex.normSq (s i) = 1) :
    let x := ∑ i, s i
    let d := y - x
    16 * var3 (key z w y s) = (∑ i, ip (s i) d ^2) - ip x d ^2/3 := by
  intro x d
  have h (i) : key z w y s i - (∑ j,key z w y s j)/3 =
      (ip (s i) d - ip x d/3)/4 := by
    rw [key_sum w y hs,key_eq w y hs]
    change center z w d + ip (s i) d/4 - (3*center z w d + ip x d/4)/3 = _
    ring
  simp only [var3,h]
  simp only [Fin.sum_univ_three]
  have e : ip x d = ip (s 0) d + ip (s 1) d + ip (s 2) d := by
    simp [x,Fin.sum_univ_three,ip,add_mul]
  rw [e];ring

theorem total_bound (hw : w^2 + Complex.normSq y = 1)
    (hs : ∀ i, z^2 + Complex.normSq (s i) = 1) :
    ∑ i, key z w y s i ≤ 1 := by
  rw [parse hw hs]
  have a := Complex.normSq_nonneg ((∑ i,s i)+y)
  exact sub_le_self _ (by positivity)

theorem dispersion_bound (hz : 0 ≤ z) (hw : w^2 + Complex.normSq y = 1)
    (hs : ∀ i, z^2 + Complex.normSq (s i) = 1) :
    ∑ i, key z w y s i ≤ sz (min z (1/3)) + 3/8*var3 (key z w y s) := by
  have pos : 0 ≤ var3 (key z w y s) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases le_total z (1/3) with h | h
  · rw [min_eq_left h]
    let r := Real.sqrt (1-z^2)
    have r2 : 0 < 1-z^2 := by nlinarith
    have rs : r^2+z^2=1 := by unfold r;rw [Real.sq_sqrt r2.le];ring
    have a (i) : ‖s i‖ = r :=
      (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by
        rw [← Complex.normSq_eq_norm_sq]
        change _ = r^2
        linarith only [rs,hs i])
    have r0 : 0 < r := Real.sqrt_pos.mpr r2
    let x := ∑ i,s i
    have m := cov_bound r0 a y
    have k := dispersion w y hs
    dsimp only at k m
    rw [← k] at m
    have n := planar_scalar hz h r0.le rs (norm_nonneg y)
      (by rw [← Complex.normSq_eq_norm_sq];exact hw : w^2 + ‖y‖^2 = 1)
      (norm_nonneg x) (ip_bound x y) (by positivity) m
    have i : Complex.normSq (x+y)=‖x‖^2+Complex.normSq y+2*ip x y := by
      simp [← Complex.normSq_eq_norm_sq,ip,Complex.normSq_apply,Complex.mul_re]
      ring
    rw [parse hw hs,sz]
    change 1 - ((3*z+w)^2 + Complex.normSq (x+y))/16 ≤ _
    rw [i]
    linarith only [n,hw]
  · rw [min_eq_right h]
    have e : sz (1/3) = 1 := by norm_num [sz]
    rw [e]
    linarith only [pos,total_bound hw hs]
end

end
end Birrell.Lat

