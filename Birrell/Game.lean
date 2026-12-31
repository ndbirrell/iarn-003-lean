module

public import Birrell.Block
public import Birrell.Gram
public import Birrell.Parseval
public import Birrell.Combine

/-! The four-letter game in adapted coordinates.
The preparations are the columns of (U;b), scaled by 1/2.
No assumption about a trace norm, optimality or a scalar upper bound is used. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

abbrev Ix := Fin 3 ⊕ Fin 1
abbrev Op := Matrix Ix Ix ℂ
def ket (U : M 3 4) (b : M 1 4) (i : Fin 4) : Matrix Ix (Fin 1) ℂ :=
  of fun a _ => Sum.elim (fun j => U j i) (fun j => b j i) a

def prep (U : M 3 4) (b : M 1 4) (i : Fin 4) : Op :=
  ket U b i * (ket U b i)ᴴ

/-- Three traceless Hermitian reflections on the 3+1 decomposition. -/
structure Readout where
  F : Fin 3 → M 3 3
  K : Fin 3 → M 3 1
  g : Fin 3 → ℝ
  herm : ∀ j, (F j).IsHermitian
  balance : ∀ j, (reflectionBlock (F j) (K j) (g j)).trace = 0
  refl : ∀ j, reflectionBlock (F j) (K j) (g j) *
    reflectionBlock (F j) (K j) (g j) = 1

def Readout.obs (R : Readout) (j : Fin 3) := reflectionBlock (R.F j) (R.K j) (R.g j)

theorem Readout.hermitian (R : Readout) (j : Fin 3) : (R.obs j)ᴴ = R.obs j := by
  simp [Readout.obs, reflectionBlock, fromBlocks_conjTranspose, (R.herm j).eq]

/-- Signed means already include 1/4 via the normalisation of ket. -/
def score (U : M 3 4) (b : M 1 4) (O : Fin 3 → Op) : ℝ :=
  1/2 + (∑ j, (O j * walsh (prep U b) j).trace.re)/6

variable {U : M 3 4} {b : M 1 4}

theorem prep_trace (h : UnitColumns U b) (i : Fin 4) :
    (prep U b i).trace = 1/4 := by
  simp only [prep, trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.conjTranspose_apply, ket, Matrix.of_apply, Complex.star_def,
    Complex.mul_conj, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    ← Complex.ofReal_sum, h i]
  norm_num

theorem signed_means (h : UnitColumns U b) (j : Fin 3) :
    walsh (prep U b) j = signedBlock (walsh (colOuter U U) j) (walsh (colOuter U b) j) := by
  have tr0 : (walsh (prep U b) j).trace = 0 := by
    fin_cases j <;> simp [walsh, trace_sub, trace_add, prep_trace h]
  have blocks (i : Fin 4) :
      prep U b i = fromBlocks (colOuter U U i) (colOuter U b i)
        (colOuter U b i)ᴴ (colOuter b b i) := by
    ext (a | a) (c | c) : 2 <;>
      simp [prep, ket, Matrix.mul_apply, colOuter, mul_comm]
  have decom : walsh (prep U b) j =
      fromBlocks (walsh (colOuter U U) j) (walsh (colOuter U b) j)
        (walsh (colOuter U b) j)ᴴ (walsh (colOuter b b) j) := by
    ext (a | a) (c | c) : 2 <;> fin_cases j <;>
      simp [walsh, blocks]
  rw [decom, trace_fromBlocks] at tr0
  have last : walsh (colOuter b b) j =
      (-(walsh (colOuter U U) j).trace) • (1 : M 1 1) := by
    ext i k : 2
    have hi : i = 0 := Subsingleton.elim _ _
    have hk : k = 0 := Subsingleton.elim _ _
    simp only [trace, Fin.sum_univ_one, diag_apply] at tr0
    rw [hi,hk, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    exact eq_neg_of_add_eq_zero_right tr0
  rw [decom, last, signedBlock]

theorem estimates (h : UnitColumns U b) (cross : U * bᴴ = 0) (R : Readout) :
    ∃ w : Shallow (score U b R.obs) (cost b),
      w.x = spread b ∧ w.e = sqF (center (U * Uᴴ)) := by
  obtain ⟨ta,aa,xx⟩ := rd_parseval U b (pop b) (cost b) (spread b)
    (fun _ => rfl) h cross rfl (spread_eq b)
  refine block_estimates _ _ _ _ R.g R.F _ R.K _ (Real.sqrt_nonneg _) ?_
    (fun j => (block_norms (R.herm j) (R.balance j) (R.refl j)).1)
    (fun j => (block_norms (R.herm j) (R.balance j) (R.refl j)).2)
    ta aa xx (matrix_B4 h cross)
  unfold score
  rw [show ∀ a : ℝ, 6*(1/2 + a/6 - 1/2) = a by intro; ring]
  apply Finset.sum_le_sum
  intro j _
  rw [signed_means h, Readout.obs, block_trace (R.herm j) (R.balance j), neg_div]

private theorem positive_squares (T : Matrix Ix (Fin 1) ℂ) :
    0 ≤ (Tᴴ * T).trace.re := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem bias_letter (h : UnitColumns U b) (R : Readout) (j : Fin 3) (i : Fin 4) :
    -(1/4) ≤ (R.obs j * prep U b i).trace.re ∧
    (R.obs j * prep U b i).trace.re ≤ 1/4 := by
  let V := ket U b i
  let W := R.obs j
  have hW : Wᴴ = W := R.hermitian j
  have h2 : W * W = 1 := R.refl j
  have hV : (Vᴴ * V).trace = 1/4 := by
    rw [trace_mul_comm]
    exact prep_trace h i
  have hh : (R.obs j * prep U b i).trace = (Vᴴ * (W * V)).trace := by
    change (W*(V*Vᴴ)).trace = _
    rw [← Matrix.mul_assoc, trace_mul_comm]
  have hwv : (W * V)ᴴ * (W * V) = Vᴴ * V := by
    rw [conjTranspose_mul,hW, Matrix.mul_assoc, ← Matrix.mul_assoc W, h2, Matrix.one_mul]
  have hw : (W * V)ᴴ * V = Vᴴ * (W * V) := by
    rw [conjTranspose_mul,hW,Matrix.mul_assoc]
  have plus := positive_squares (V + W * V)
  have minus := positive_squares (V - W * V)
  rw [hh]
  simp only [conjTranspose_add,conjTranspose_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,hwv,hw,trace_add,trace_sub,hV,Complex.add_re,
    Complex.sub_re] at plus minus
  norm_num at plus minus
  constructor <;> linarith

theorem score_le_one (h : UnitColumns U b) (R : Readout) :
    score U b R.obs ≤ 1 := by
  have per (j : Fin 3) : (R.obs j * walsh (prep U b) j).trace.re ≤ 1 := by
    have a := bias_letter h R j 0
    have b₁ := bias_letter h R j 1
    have c := bias_letter h R j 2
    have d := bias_letter h R j 3
    fin_cases j <;> simp [walsh, Matrix.mul_add, Matrix.mul_sub] at * <;> linarith
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun j _ => per j)
  norm_num at tot
  unfold score
  linarith only [tot]

theorem spread_le (b : M 1 4) : spread b ≤ cost b := by
  have nn (i : Fin 4) : 0 ≤ pop b i :=
    mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  have s : ∑ i, pop b i = 4*cost b := by unfold cost; ring
  have t (i : Fin 4) : pop b i ≤ 4*cost b := by
    rw [← s]
    exact Finset.single_le_sum (f := pop b) (fun j _ => nn j) (Finset.mem_univ i)
  have aux : (∑ i, (pop b i - cost b)^2) ≤ ∑ i, (2*cost b*pop b i + (cost b)^2) := by
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_right (t i) (nn i)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, s] at aux
  norm_num at aux
  nlinarith only [aux, spread_eq b, cost_nonneg b, sq_nonneg (spread b - cost b)]


private theorem weighted {y z A B a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hB : 0 ≤ B) (hy : y^2 ≤ a*A) (hz : z^2 ≤ b*B) :
    (y+z)^2 ≤ (a+b)*(A+B) := by
  rcases hb.eq_or_lt with z0 | pos
  · subst b
    have : z = 0 := by nlinarith
    subst z
    linarith only [hy, mul_nonneg ha.le hB]
  apply le_of_mul_le_mul_left _ (mul_pos ha pos)
  linarith only [sq_nonneg (b*y-a*z),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ b*(a+b) by positivity),
    mul_le_mul_of_nonneg_left hz (show 0 ≤ a*(a+b) by positivity)]

/-- The direct Appendix B line, including zero cost. This argument does not
use the diagonal estimate in the record. -/
theorem direct_estimate {p q : ℝ} (w : Shallow p q) (hx : 0 ≤ w.x)
    (hxq : w.x ≤ q) (he : 0 ≤ w.e) (hp : p ≤ 1) :
    p ≤ 88975/100000 + 13/8*q := by
  have h := weighted (a := 6+2*w.s^2) (b := 2-2*w.s^2) (B := 6*w.X)
    (by positivity) (by linarith only [w.s_sq]) (by linarith only [w.X_nn]) w.y_sq
    (show w.z^2 ≤ (2-2*w.s^2)*(6*w.X) by linarith only [w.z_sq])
  have hs : w.s ≤ 1 := by nlinarith only [w.s_sq]
  apply direct (y := (w.y+w.z)/6) hx hxq hp
  · linarith only [w.success, mul_le_mul_of_nonneg_right hs hx]
  · linarith only [h, w.retained, w.cross, he]

/-- Two shallow bounds and the independent 13/8 bound for the actual
four-column model, without any scalar certificates as hypotheses. -/
theorem matrix_lines (h : UnitColumns U b) (cross : U * bᴴ = 0) (R : Readout) :
    score U b R.obs ≤ 895775/1000000 + 19/20*cost b ∧
    score U b R.obs ≤ 88975/100000 + 9/8*cost b ∧
    score U b R.obs ≤ 88975/100000 + 13/8*cost b := by
  obtain ⟨w,wx,we⟩ := estimates h cross R
  have hp := score_le_one h R
  have hq := cost_nonneg b
  have hd := direct_estimate w (wx.symm ▸ (show 0 ≤ spread b from Real.sqrt_nonneg _))
    (wx.symm ▸ spread_le b) (we.symm ▸ sqF_nonneg _) hp
  refine ⟨?_, ?_, hd⟩
  · by_cases lo : 0 < cost b
    · by_cases hi : cost b ≤ 11/100
      · linarith only [shallow w lo hi (Q₁₉_pos hq hi)]
      · linarith
    · linarith
  · by_cases lo : 0 < cost b
    · by_cases hi : cost b ≤ 11/100
      · linarith only [shallow w lo hi (Q₉_pos hq hi)]
      · linarith
    · linarith

end
end Birrell
