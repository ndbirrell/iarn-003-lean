module

public import Birrell.DecodeBase

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

theorem phases {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hba : b ≤ a+c) (hca : c ≤ a+b) :
    ∃ x y : ℂ, (starRingEnd ℂ) x*x=1 ∧ (starRingEnd ℂ) y*y=1 ∧
      Complex.normSq ((a:ℂ) + x*b + y*c) = (max (a-b-c) 0)^2 := by
  by_cases h : a-b-c ≥ 0
  · refine ⟨-1,-1,by simp,by simp,?_⟩
    rw [max_eq_left h,show (a:ℂ) + -1*b + -1*c = ((a-b-c:ℝ):ℂ) by push_cast;ring,
      Complex.normSq_ofReal,sq]
  replace h := lt_of_not_ge h
  have cp : 0 < c := by linarith
  let u := (c^2-a^2-b^2)/(2*a*b)
  have hu : 2*a*b*u = c^2-a^2-b^2 := by unfold u;field_simp
  have l : -1 ≤ u := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*a*b by positivity)
    nlinarith [mul_nonneg (show 0 ≤ c+b-a by linarith) (show 0 ≤ c+a-b by linarith)]
  have r : u ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*a*b by positivity)
    nlinarith
  let x : ℂ := ⟨u,Real.sqrt (1-u^2)⟩
  have xx : Complex.normSq x = 1 := by
    rw [Complex.normSq_apply]
    change u*u + Real.sqrt (1-u^2)*Real.sqrt (1-u^2) = 1
    rw [Real.mul_self_sqrt (by nlinarith)];ring
  have zz : Complex.normSq ((a:ℂ)+x*b) = c*c := by
    rw [Complex.normSq_add,Complex.normSq_ofReal]
    simp only [map_mul,xx,Complex.normSq_ofReal,one_mul,Complex.conj_ofReal,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
    simp only [x]
    nlinarith
  let y := -((a:ℂ)+x*b)/(c:ℂ)
  have yy : Complex.normSq y = 1 := by
    unfold y
    rw [Complex.normSq_div,Complex.normSq_neg,zz,Complex.normSq_ofReal]
    exact div_self (by positivity)
  have unit (z : ℂ) (n : Complex.normSq z = 1) : (starRingEnd ℂ) z*z = 1 := by
    rw [mul_comm,Complex.mul_conj,n,Complex.ofReal_one]
  refine ⟨x,y,unit x xx,unit y yy,?_⟩
  rw [max_eq_right h.le,show (a:ℂ)+x*b+y*c=0 by
    unfold y
    rw [div_mul_cancel₀ _ (by exact_mod_cast cp.ne')];ring]
  simp

end
end Birrell.Decode
