module

public import Birrell.Base
public import Mathlib.Tactic.FieldSimp

/-! Paper 2, Appendix B, equation (B4).
The four state columns are divided by two. U is the retained 3 by 4
block and b is the discarded row. This proof uses a scaled Gram residual
to include q=0 and does not choose an ordered singular basis. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

def pop (b : M 1 4) (i : Fin 4) : ℝ := 4 * Complex.normSq (b 0 i)
def cost (b : M 1 4) : ℝ := (∑ i, pop b i) / 4
def spread (b : M 1 4) : ℝ := Real.sqrt ((∑ i, (pop b i - cost b)^2) / 12)

def UnitColumns (U : M 3 4) (b : M 1 4) : Prop :=
  ∀ i, (∑ a, Complex.normSq (U a i)) + Complex.normSq (b 0 i) = 1/4

theorem spread_eq (b : M 1 4) :
    (∑ i, (pop b i - cost b)^2) / 4 = 3*(spread b)^2 := by
  unfold spread
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem cost_sum (b : M 1 4) : cost b = ∑ i, Complex.normSq (b 0 i) := by
  unfold cost pop
  rw [← Finset.mul_sum]
  ring

theorem cost_nonneg (b : M 1 4) : 0 ≤ cost b := by
  rw [cost_sum]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem gram_diag {m n : ℕ} (U : M m n) (i : Fin n) :
    (Uᴴ * U) i i = ↑(∑ a, Complex.normSq (U a i)) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]

theorem tr_retained {U : M 3 4} {b : M 1 4} (h : UnitColumns U b) :
    (U * Uᴴ).trace = 1 - (cost b : ℂ) := by
  have hh : (∑ i, ∑ a, Complex.normSq (U a i)) + cost b = 1 := by
    rw [cost_sum, ← Finset.sum_add_distrib]
    simp [show ∀ i, (∑ a, Complex.normSq (U a i)) + Complex.normSq (b 0 i) = 1/4 from h]
  rw [trace_mul_comm]
  simp only [Matrix.trace, diag_apply, gram_diag, ← Complex.ofReal_sum,
    eq_sub_iff_add_eq, ← Complex.ofReal_add, hh, Complex.ofReal_one]

theorem discarded (b : M 1 4) :
    b * bᴴ = (cost b : ℂ) • (1 : M 1 1) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  simp [hi, hj, cost_sum, Matrix.mul_apply, Complex.mul_conj]

/-- The right-hand residual times q. For positive q the transported
rank-one projector is bᴴ b / q. -/
def scaledResidual (U : M 3 4) (b : M 1 4) : M 4 4 :=
  let q : ℂ := cost b
  let r := (1-q)/3
  (q • (Uᴴ * U) + r • (bᴴ * b)) - (q*r) • (1 : M 4 4)

private theorem trace_shift {n : ℕ} (A : M n n) (r : ℂ) :
    ((A-r • (1 : M n n)) * (A-r • (1 : M n n))).trace =
    (A*A).trace - 2*r*A.trace + n*r^2 := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul, trace_one,
    Fintype.card_fin]
  ring

private theorem moments (U : M 3 4) (b : M 1 4) (cross : U * bᴴ = 0)
    (q r : ℂ) :
    let Y := q • (Uᴴ * U) + r • (bᴴ * b)
    Y.trace = q*(U * Uᴴ).trace + r*(cost b : ℂ) ∧
    (Y*Y).trace = q^2*((U * Uᴴ)*(U * Uᴴ)).trace + r^2*(cost b : ℂ)^2 := by
  have cross' : b * Uᴴ = 0 := by
    simpa using congrArg Matrix.conjTranspose cross
  have ab : Uᴴ * U * (bᴴ * b) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, cross, Matrix.zero_mul, Matrix.mul_zero]
  have ba : bᴴ * b * (Uᴴ * U) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, cross', Matrix.zero_mul, Matrix.mul_zero]
  have tb : (bᴴ * b).trace = (cost b : ℂ) := by
    rw [trace_mul_comm, discarded, trace_smul, trace_one]
    simp
  have bb : bᴴ * b * (bᴴ * b) = (cost b : ℂ) • (bᴴ * b) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, discarded, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
  have aa : (Uᴴ * U * (Uᴴ * U)).trace = ((U * Uᴴ)*(U * Uᴴ)).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm Uᴴ]
    simp only [Matrix.mul_assoc]
  dsimp
  constructor
  · rw [trace_add, trace_smul, trace_smul, trace_mul_comm Uᴴ, tb]
    rfl
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, ab, ba,
      bb, smul_zero, zero_add, add_zero, trace_add, trace_smul, aa, tb, smul_eq_mul]
    ring

theorem residual_norm {U : M 3 4} {b : M 1 4} (h : UnitColumns U b)
    (cross : U * bᴴ = 0) :
    sqF (scaledResidual U b) = (cost b)^2 * sqF (center (U * Uᴴ)) := by
  let q : ℂ := cost b
  let r : ℂ := (1-q)/3
  have hc : (center (U * Uᴴ))ᴴ = center (U * Uᴴ) := by
    unfold center
    rw [tr_retained h]
    simp
  have he : (scaledResidual U b)ᴴ = scaledResidual U b := by
    simp [scaledResidual]
  have eq : (scaledResidual U b * scaledResidual U b).trace =
      q^2 * (center (U * Uᴴ) * center (U * Uᴴ)).trace := by
    obtain ⟨h₁,h₂⟩ := moments U b cross q r
    change ((q • (Uᴴ * U) + r • (bᴴ * b) - (q*r) • (1 : M 4 4)) *
      (q • (Uᴴ * U) + r • (bᴴ * b) - (q*r) • (1 : M 4 4))).trace = _
    unfold center
    rw [trace_shift, trace_shift, h₁, h₂, tr_retained h]
    unfold r q
    ring
  unfold sqF hs
  rw [hc, he, eq]
  unfold q
  rw [← Complex.ofReal_pow]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem scaled_diagonal {U : M 3 4} {b : M 1 4} (h : UnitColumns U b) (i : Fin 4) :
    12 * (scaledResidual U b i i).re =
      (1-4*cost b)*(pop b i-cost b) := by
  simp only [scaledResidual, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, gram_diag, Matrix.one_apply_eq, mul_one, Fin.sum_univ_one]
  rw [show (∑ a, Complex.normSq (U a i)) = 1/4 - Complex.normSq (b 0 i)
    from eq_sub_iff_add_eq.mpr (h i)]
  simp [pop, Complex.mul_re]
  ring

theorem diagonal_le_sqF {n : ℕ} (A : M n n) :
    (∑ i, (A i i).re^2) ≤ sqF A := by
  rw [sqF_entries]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans _ (Finset.single_le_sum (f := fun j => Complex.normSq (A j i))
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i))
  rw [Complex.normSq_apply]
  nlinarith [sq_nonneg (A i i).im]

/-- B4 with the manuscript normalisation, valid also at q=0.
The only hypotheses are the four column lengths and vanishing cross block. -/
theorem matrix_B4 {U : M 3 4} {b : M 1 4} (h : UnitColumns U b)
    (cross : U * bᴴ = 0) :
    (1-4*cost b)^2 * (spread b)^2 ≤ 12*(cost b)^2 * sqF (center (U * Uᴴ)) := by
  have d := diagonal_le_sqF (scaledResidual U b)
  rw [residual_norm h cross] at d
  have v : (∑ i, (pop b i-cost b)^2) = 12*(spread b)^2 := by
    linarith only [spread_eq b]
  have total : 12^2 * (∑ i, (scaledResidual U b i i).re^2) =
      (1-4*cost b)^2 * (∑ i, (pop b i-cost b)^2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_pow, ← mul_pow, scaled_diagonal h i]
  rw [v] at total
  linarith only [total, d]

/-- The Gram residual E' in (B4). -/
def rightResidual (U : M 3 4) (b : M 1 4) : M 4 4 :=
  ((cost b : ℂ)⁻¹) • scaledResidual U b

theorem sqF_scale {m n : ℕ} (A : M m n) (c : ℝ) :
    sqF ((c : ℂ) • A) = c^2 * sqF A := by
  rw [sqF_entries, sqF_entries, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem B4_positive {U : M 3 4} {b : M 1 4} (h : UnitColumns U b)
    (cross : U * bᴴ = 0) (pos : 0 < cost b) :
    (∀ i, (rightResidual U b i i).re =
      (1-4*cost b)*(pop b i-cost b)/(12*cost b)) ∧
    sqF (rightResidual U b) = sqF (center (U * Uᴴ)) ∧
    (1-4*cost b)^2*(spread b)^2 / (12*(cost b)^2) ≤ sqF (center (U * Uᴴ)) := by
  refine ⟨?_, ?_, (div_le_iff₀ (by positivity)).mpr ?_⟩
  · intro i
    rw [rightResidual, ← Complex.ofReal_inv, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← scaled_diagonal h i]
    field_simp
  · rw [rightResidual, ← Complex.ofReal_inv, sqF_scale, residual_norm h cross]
    field_simp
  · rw [mul_comm (sqF _)]
    exact matrix_B4 h cross

end
end Birrell
