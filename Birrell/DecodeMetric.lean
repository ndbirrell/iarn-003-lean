module

public import Birrell.DecodeBase

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

private theorem young (x y : ℂ) (u h : ℝ) (hh : 0 ≤ h) (hz : h = 0 → y = 0) :
    2*u*(star x * y).re ≤ h*u^2*Complex.normSq x + (1/h)*Complex.normSq y := by
  rcases hh.eq_or_lt with e|e
  · rw [hz e.symm,← e]; simp
  have t := Complex.normSq_nonneg (((h*u : ℝ) : ℂ)*x-y)
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im] at t ⊢
  field_simp
  linarith only [t]

def energy (t : Fin 4 → ℝ) (M : M 4 4) :=
  ∑ k, ∑ l, metric t k l * Complex.normSq (M k l)

private theorem mass (U : M 4 4) (hu : U.IsHermitian) (h2 : U*U=1)
    (t : Fin 4 → ℝ) (ht : ∑ k, t k = 1) :
    (∑ k, ∑ l, ((t k+t l)/2)*Complex.normSq (U k l)) = 1 := by
  have hr (k) : ∑ l, Complex.normSq (U k l) = 1 := by
    have e := congrArg (fun A : M 4 4 => A k k) (show U*Uᴴ=1 by rw [hu.eq,h2])
    simpa [Matrix.mul_apply,Complex.star_def,Complex.mul_conj,← Complex.ofReal_sum,
      Complex.ofReal_eq_one] using e
  have hc (l) : ∑ k, Complex.normSq (U k l) = 1 := by
    have e := hr l
    simp_rw [show ∀ k, U l k = star (U k l) from fun k => by
      rw [← Matrix.conjTranspose_apply,hu.eq], Complex.star_def,Complex.normSq_conj] at e
    exact e
  simp only [div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib]
  have e : ∑ k, ∑ l, t l * Complex.normSq (U k l) = 1 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hc,mul_one,ht]
  rw [e]
  simp only [← Finset.mul_sum,hr,mul_one,ht]
  norm_num

theorem energy_bound {X U : M 4 4} (hu : U.IsHermitian) (h2 : U*U=1)
    {t : Fin 4 → ℝ} (hn : ∀ k, 0 ≤ t k) (ht : ∑ k, t k = 1)
    (hz : ∀ k l, t k+t l = 0 → X k l = 0) :
    ((U*X).trace.re)^2 ≤ energy t X := by
  let u := (U*X).trace.re
  have h (k l) : 2*u*(star (U k l) * X k l).re ≤
      u^2 * (((t k+t l)/2)*Complex.normSq (U k l)) +
      metric t k l * Complex.normSq (X k l) := by
    have z := young (U k l) (X k l) u ((t k+t l)/2)
      (by have := hn k; have := hn l; positivity) (fun e => hz k l (by linarith))
    rw [show 1 / ((t k+t l)/2) = metric t k l by unfold metric; rw [div_div_eq_mul_div,one_mul]] at z
    linarith
  have sum := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    Finset.sum_le_sum (s := Finset.univ) fun l _ => h k l
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at sum
  have e : (∑ k, ∑ l, (star (U k l) * X k l).re) = u := by
    rw [Finset.sum_comm,← hs_entries,hs,hu.eq]
  rw [e,mass U hu h2 t ht] at sum
  change u^2 ≤ _
  unfold energy
  linarith

def shiftCost (t : Fin 4 → ℝ) (M : M 4 4) (z : ℝ) :=
  ∑ k, (z^2 - 2*z*(M k k).re) / t k

theorem shift_energy (t : Fin 4 → ℝ) (M : M 4 4) (z : ℝ) :
    energy t (M - (z : ℂ) • (1 : Birrell.M 4 4)) = energy t M + shiftCost t M z := by
  unfold energy shiftCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_eq_iff_eq_add',← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · simp [metric,Complex.normSq_apply]
    ring
  · intro i _ hi
    simp [Matrix.one_apply_ne hi.symm]
  · simp

end
end Birrell.Decode
