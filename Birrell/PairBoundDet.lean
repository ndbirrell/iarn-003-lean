module

public import Birrell.DecodeBase

@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1500000

theorem pair_spec_det (V : unitary (M 4 4)) (d : Fin 4 → ℝ) :
    (spectralMat V d).det = ↑(∏ i, d i) := by
  have h := congrArg Matrix.det (show (V : M 4 4) * (V : M 4 4)ᴴ = 1 from V.property.2)
  rw [det_mul,det_one] at h
  rw [spectralMat,det_mul,det_mul,det_diagonal,mul_right_comm,h,one_mul,Complex.ofReal_prod]

private theorem pair_num (x y z w : ℝ) (e : |x|+|y|=|z|+|w|) :
    2*(x*x+y*y+z*z+w*w)+8*Real.sqrt (|x| * |y| * |z| * |w|) ≤ (|x|+|y|+|z|+|w|)^2 := by
  have k : 2 * Real.sqrt (|x| * |y| * |z| * |w|) ≤ |x| * |y| + |z| * |w| := by
    have l : 0 ≤ |x| * |y| * |z| * |w| := by positivity
    rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 2),Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    nlinarith [sq_nonneg (|x| * |y|-|z| * |w|),Real.sq_sqrt l,
      show 0 ≤ |x| * |y|+|z| * |w| by positivity]
  nlinarith only [k,sq_abs x,sq_abs y,sq_abs z,sq_abs w,congrArg (fun a : ℝ => (a-(|z|+|w|))^2) e]

theorem pair_det_sign {A W : M 4 4} (h : BalancedSign A W) (ht : A.trace = 0) :
    2 * (A * A).trace.re + 8 * Real.sqrt A.det.re ≤ traceNorm A ^ 2 := by
  have ts := h.traceless
  obtain ⟨V,d,s,he,hv,hs,hr,_⟩ := h.basis
  rw [hv,spectral_trace] at ts
  rw [he,spectral_trace] at ht
  rw [Complex.ofReal_eq_zero] at ts ht
  rw [he,spectral_mul,spectral_trace,Complex.ofReal_re,pair_spec_det,Complex.ofReal_re,
    spectral_traceNorm]
  have aux (i) : s i * |d i| = d i := by
    rw [← hr i,← mul_assoc]
    rcases hs i with h|h <;> simp [h]
  have p : |d 0|+|d 1|=|d 2|+|d 3| ∨ |d 0|+|d 2|=|d 1|+|d 3| ∨
      |d 0|+|d 3|=|d 1|+|d 2| := by
    have a := aux 0; have b := aux 1; have c := aux 2; have l := aux 3
    simp [Fin.sum_univ_succ] at ht ts
    rcases hs 0 with e0|e0 <;> rcases hs 1 with e1|e1 <;> rcases hs 2 with e2|e2 <;>
      rcases hs 3 with e3|e3 <;> simp only [e0,e1,e2,e3] at ts a b c l <;>
      first | left; linarith | right; left; linarith | right; right; linarith
  simp [Fin.sum_univ_succ,Fin.prod_univ_succ]
  have k := Real.sqrt_le_sqrt (le_abs_self (d 0 * (d 1 * (d 2 * d 3))))
  simp only [abs_mul] at k
  rcases p with e|e|e
  · have l := pair_num (d 0) (d 1) (d 2) (d 3) e
    ring_nf at k l ⊢
    linarith only [k,l]
  · have l := pair_num (d 0) (d 2) (d 1) (d 3) e
    ring_nf at k l ⊢
    linarith only [k,l]
  · have l := pair_num (d 0) (d 3) (d 1) (d 2) e
    ring_nf at k l ⊢
    linarith only [k,l]

theorem pair_det_lower {X : M 4 4} (hn : ∀ i, (Xᴴ * X) i i = 1/4) (j : Fin 3) :
    let A := walsh (colOuter X X) j
    2 * (A * A).trace.re + 8 * Real.sqrt A.det.re ≤ traceNorm A ^ 2 := by
  let D (i k : Fin 4) : M 4 2 := X.submatrix id ![i,k]
  have de (i k : Fin 4) : D i k * (D i k)ᴴ = colOuter X X i + colOuter X X k := by
    ext a b : 2
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    rfl
  have h : ∃ U V : M 4 2, walsh (colOuter X X) j = U * Uᴴ - V * Vᴴ := by
    fin_cases j
    · exact ⟨D 0 1,D 2 3,by rw [de,de]; rfl⟩
    · exact ⟨D 0 2,D 1 3,by rw [de,de]; simp [walsh]; abel⟩
    · exact ⟨D 0 3,D 1 2,by rw [de,de]; simp [walsh]; abel⟩
  obtain ⟨U,V,hu⟩ := h
  obtain ⟨W,hw⟩ := balanced_sign (Fintype.card_fin 4) U V hu
  apply pair_det_sign hw
  fin_cases j <;> simp [walsh,trace_add,trace_sub,letters4_trace hn]
end
end Birrell

