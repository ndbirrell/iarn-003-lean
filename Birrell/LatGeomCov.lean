module

public import Birrell.LatDefs

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open scoped ComplexConjugate
noncomputable section


/-- Real Euclidean product in the transverse plane. -/
def ip (x y : ℂ) := (x * conj y).re

theorem ip_bound (x y : ℂ) : -ip x y ≤ ‖x‖*‖y‖ := by
  have h := Complex.abs_re_le_norm (x*conj y)
  rw [norm_mul,RCLike.norm_conj] at h
  exact (neg_le_abs _).trans h

private theorem roots {s : Fin 3 → ℂ} {r : ℝ} (hr : 0 < r) (h : ∀ i, ‖s i‖ = r) :
    ‖s 0*s 1 + s 1*s 2 + s 2*s 0‖ = r * ‖∑ i, s i‖ := by
  have e (i) : s i * conj (s i) = (r:ℂ)^2 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h,Complex.ofReal_pow]
  have id : (s 0*s 1 + s 1*s 2 + s 2*s 0) * (r:ℂ)^2 =
      (s 0*s 1*s 2) * conj (∑ i,s i) := by
    rw [Fin.sum_univ_three,map_add,map_add]
    linear_combination -s 1*s 2*e 0 - s 0*s 2*e 1 - s 0*s 1*e 2
  apply mul_right_cancel₀ (show r^2 ≠ 0 by positivity)
  have g := congrArg norm id
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    norm_mul,RCLike.norm_conj,norm_mul,norm_mul,h,h,h] at g
  rw [g]
  ring

private theorem double_ip (x d : ℂ) :
    2*ip x d ^2 = ‖x‖^2*‖d‖^2 + (x^2 * (conj d)^2).re := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp [ip,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  ring

private theorem cauchy {s : Fin 3 → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ i, ‖s i‖ = r) (d : ℂ) :
    (3*r^2 - ‖∑ i, s i‖^2 - 2*‖∑ i, s i‖*r)/2 * ‖d‖^2 +
      (ip (∑ i, s i) d)^2 ≤ ∑ i, (ip (s i) d)^2 := by
  let x := ∑ i,s i
  let p := s 0*s 1 + s 1*s 2 + s 2*s 0
  let f := fun z : ℂ => (z^2 * (conj d)^2).re
  have e : x^2 * (conj d)^2 =
      s 0^2 * (conj d)^2 + s 1^2 * (conj d)^2 + s 2^2 * (conj d)^2 +
      (p * (conj d)^2 + p * (conj d)^2) := by
    unfold x p
    rw [Fin.sum_univ_three];ring
  have k := congrArg Complex.re e
  simp only [Complex.add_re] at k
  have n := (le_abs_self _).trans (Complex.abs_re_le_norm (p * (conj d)^2))
  have np : ‖p‖ = r * ‖x‖ := roots hr h
  rw [norm_mul,np,norm_pow,RCLike.norm_conj] at n
  have v i : 2*ip (s i) d ^2 = r^2*‖d‖^2 + f (s i) := by rw [double_ip,h]
  change (3*r^2-‖x‖^2-2*‖x‖*r)/2*‖d‖^2+ip x d ^2 ≤ _
  rw [Fin.sum_univ_three]
  unfold f at v
  linarith only [v 0,v 1,v 2,k,n,double_ip x d]

theorem cov_bound {s : Fin 3 → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ i, ‖s i‖ = r) (y : ℂ) :
    let x := ∑ i, s i
    let d := y-x
    let a := ‖x‖
    let b := ‖y‖
    let j := -ip x y
    (3*r^2-a^2-2*a*r)/2*(a^2+b^2+2*j) + 2/3*(a^2+j)^2 ≤
      (∑ i, ip (s i) d ^2) - ip x d ^2/3 := by
  intro x d a b j
  have hd : ‖d‖^2 = a^2+b^2+2*j := by
    unfold d a b j
    simp [← Complex.normSq_eq_norm_sq,ip,Complex.normSq_apply,Complex.mul_re]
    ring
  have he : ip x d = -(a^2+j) := by
    unfold d a j
    simp [← Complex.normSq_eq_norm_sq,ip,Complex.normSq_apply,Complex.mul_re]
    ring
  have l := cauchy hr h d
  change (3*r^2-a^2-2*a*r)/2 * ‖d‖^2 + ip x d ^2 ≤ _ at l
  rw [hd,he] at l
  rw [he]
  linarith only [l]

end
end Birrell.Lat

