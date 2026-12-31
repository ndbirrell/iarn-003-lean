module

public import Birrell.StatBox
public import Birrell.StatCorrection

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory Filter
noncomputable section

variable {ι : Type} [Fintype ι] {r w g : ι → ℝ} {N : ℕ}
    {l u v d s : ℝ}

theorem Moments.scale (h : Moments w g l u v d) (hv : 0 < v)
    (hs : 0 < s) (sq : s^2 ≤ N*v) : s ≤ logScale w g N := by
  have p := hv.le.trans h.variance
  rw [logScale,← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply (Real.le_sqrt hs.le (mul_nonneg (Nat.cast_nonneg _) p)).mpr
  exact sq.trans (mul_le_mul_of_nonneg_left h.variance (Nat.cast_nonneg _))

theorem Moments.delta (h : Moments w g l u v d) (hv : 0 < v)
    (hs : 0 < s) (hd : 0 ≤ d) (sq : s^2 ≤ N*v) :
    deltaBE w g N ≤ d / (2*v*s) := by
  have b := h.scale hv hs sq
  have pos := hv.trans_le h.variance
  have bp := hs.trans_le b
  refine (div_le_div_of_nonneg_right h.third (show 0 ≤ 2*logVar w g*logScale w g N by
    positivity)).trans ?_
  exact div_le_div_of_nonneg_left hd (by positivity)
    (mul_le_mul (by exact mul_le_mul_of_nonneg_left h.variance (by norm_num)) b
      hs.le (by positivity))

theorem sqrt_constants : 2.5066279 ≤ Real.sqrt (2*Real.pi) ∧
    2*Real.sqrt 3 ≤ 3.464101616 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_d6]
  · have h : Real.sqrt 3 ≤ 1.732050808 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith

/-- Numerical information only. There is no distribution approximation
assumption here or in the concrete row certificates. -/
structure RefinedCertificate (r g : ι → ℝ) (N : ℕ) (E B : ℝ) : Prop where
  variance : 0 < logVar (tilt r g (1/2)) g
  scale : 0 < logScale (tilt r g (1/2)) g N
  endpoint : refined r g 0.00001 N 2 < E
  bounded : refined r g 0.00001 N (2 * Real.sqrt 3) < B

theorem certify_refined {E B M : ℝ}
    (h : Moments (tilt r g (1/2)) g l u v d)
    (mass : ∀ i, 0 ≤ r i)
    (hm : markovScale r g 0.00001 N ≤ M)
    (hv : 0 < v) (hs : 0 < s) (hd : 0 ≤ d) (sq : s^2 ≤ N*v)
    (e : M * (2 / (s * 2.5066279) + 2 * (d / (2*v*s))) < E)
    (b : M * (3.464101616 / (s * 2.5066279) + 2 * (d / (2*v*s))) < B) :
    RefinedCertificate r g N E B := by
  let q := tilt r g (1/2)
  have nn : 0 ≤ inverseMoment r g :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mass i) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have sc : 0 ≤ markovScale r g 0.00001 N :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg nn _)
  have sp := h.scale hv hs sq
  have dv := h.delta hv hs hd sq
  have ax : s * 2.5066279 ≤ logScale q g N * Real.sqrt (2 * Real.pi) :=
    mul_le_mul sp sqrt_constants.1 (by norm_num) (hs.le.trans sp)
  have aux (A C : ℝ) (ac : A ≤ C) (hc : 0 ≤ C) :
      refined r g 0.00001 N A ≤ M * (C / (s * 2.5066279) + 2 * (d / (2*v*s))) := by
    have j : A / (logScale q g N * Real.sqrt (2 * Real.pi)) ≤ C / (s * 2.5066279) :=
      (div_le_div_of_nonneg_right ac ((by positivity : 0 ≤ s * 2.5066279).trans ax)).trans
        (div_le_div_of_nonneg_left hc (by positivity) ax)
    exact (mul_le_mul_of_nonneg_left
      (add_le_add j (mul_le_mul_of_nonneg_left dv (by norm_num : (0:ℝ) ≤ 2))) sc).trans
        (mul_le_mul_of_nonneg_right hm (by positivity))
  exact ⟨hv.trans_le h.variance, hs.trans_le sp,
    (aux 2 2 le_rfl (by norm_num)).trans_lt e,
    (aux _ _ sqrt_constants.2 (by norm_num)).trans_lt b⟩

structure ShortCertificate (r g : ι → ℝ) (N : ℕ) (a D F : ℝ) : Prop where
  variance : 0 < logVar r g
  scale : 0 < logScale r g N
  margin : a < Real.log (1/0.00001) - 2.6 - N*meanLog r g + 2*logScale r g N
  delta : deltaBE r g N < D
  recover : correction r g 2.6 N < F

theorem certify_short {a D F : ℝ}
    (h : Moments r g l u v d)
    (recov : correction r g 2.6 N < F)
    (hv : 0 < v) (hs : 0 < s) (hd : 0 ≤ d) (sq : s^2 ≤ N*v)
    (ma : a < 11.51292546 - 2.6 - N*u + 2*s)
    (delta : d/(2*v*s) < D) :
    ShortCertificate r g N a D F := by
  have sl := h.scale hv hs sq
  refine ⟨hv.trans_le h.variance,hs.trans_le sl,ma.trans_le ?_,
    (h.delta hv hs hd sq).trans_lt delta,recov⟩
  exact add_le_add (sub_le_sub (sub_le_sub_right ell_lower _)
    (mul_le_mul_of_nonneg_left h.right (Nat.cast_nonneg _)))
      (mul_le_mul_of_nonneg_left sl (by norm_num))

end
end Birrell.Stat
