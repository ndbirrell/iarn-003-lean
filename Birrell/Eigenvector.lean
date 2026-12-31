module

public import Birrell.Gram

/-! B4 without a choice of retained basis.
C has the four preparation vectors divided by 2 as columns. Given a unit
discarded direction v, the row b is vᴴ C. The real cost q is inferred. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

def retainedError (C : M 4 4) (v : M 4 1) (q : ℝ) : M 4 4 :=
  C * Cᴴ - (q : ℂ) • (v*vᴴ) - ((1-(q:ℂ))/3) • (1 - v*vᴴ)

private def shifted (H B : M 4 4) (q r : ℂ) :=
  q • H - (q-r) • B - (q*r) • (1 : M 4 4)

private theorem shifted_square (H B : M 4 4) (q r : ℂ)
    (hb : H*B = q • B) (bb : B*B = q • B) (tr : B.trace = q) :
    (shifted H B q r * shifted H B q r).trace =
      q^2*(H*H).trace - 2*q^2*r*H.trace - q^4 + 2*q^3*r + 3*q^2*r^2 := by
  have bh : (B*H).trace = q^2 := by
    rw [trace_mul_comm,hb,trace_smul,tr,smul_eq_mul,pow_two]
  simp only [shifted, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hb, bb, trace_sub, trace_smul, bh, tr, smul_eq_mul,
    trace_one, Fintype.card_fin]
  ring

private theorem row_cost (C : M 4 4) (v : M 4 1) (q : ℝ)
    (unit : vᴴ*v = 1) (eigen : C*Cᴴ*v = (q:ℂ) • v) :
    cost (vᴴ*C) = q := by
  have eq := discarded (vᴴ*C)
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc C, eigen, Matrix.mul_smul, unit] at eq
  have entry := congrArg (fun A : M 1 1 => (A 0 0).re) eq
  simpa using entry.symm

private theorem shift_transfer (C : M 4 4) (v : M 4 1) (q : ℝ)
    (unit : vᴴ*v = 1) (eigen : C*Cᴴ*v = (q:ℂ) • v) :
    let b := vᴴ*C
    let r := (1-(q:ℂ))/3
    sqF (shifted (Cᴴ*C) (bᴴ*b) q r) = q^2*sqF (retainedError C v q) := by
  let b := vᴴ*C
  let r := (1-(q:ℂ))/3
  have vv : (v*vᴴ)*(v*vᴴ) = v*vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ,unit,Matrix.one_mul]
  have bb : b*bᴴ = (q:ℂ) • (1 : M 1 1) := by rw [discarded, show cost b = q from
    row_cost C v q unit eigen]
  have left := shifted_square (C*Cᴴ) ((q:ℂ) • (v*vᴴ)) q r
    (by rw [Matrix.mul_smul, ← Matrix.mul_assoc, eigen, Matrix.smul_mul])
    (by rw [Matrix.smul_mul, Matrix.mul_smul,vv])
    (by rw [trace_smul, trace_mul_comm, unit,trace_one]; simp)
  have gh : (Cᴴ*C)*bᴴ = (q:ℂ) • bᴴ := by
    unfold b
    rw [conjTranspose_mul,conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc C, eigen, Matrix.mul_smul]
  have right := shifted_square (Cᴴ*C) (bᴴ*b) q r
    (by rw [← Matrix.mul_assoc, gh, Matrix.smul_mul])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, bb, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul])
    (by rw [trace_mul_comm,bb,trace_smul,trace_one]; simp)
  have hh : ((Cᴴ*C)*(Cᴴ*C)).trace = ((C*Cᴴ)*(C*Cᴴ)).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm Cᴴ]
    simp only [Matrix.mul_assoc]
  have id : shifted (C*Cᴴ) ((q:ℂ) • (v*vᴴ)) q r = (q:ℂ) • retainedError C v q := by
    unfold shifted retainedError r
    module
  rw [hh,trace_mul_comm Cᴴ] at right
  rw [id] at left
  change sqF (shifted (Cᴴ*C) (bᴴ*b) q r) = _
  rw [← sqF_scale]
  have h₁ : (shifted (Cᴴ*C) (bᴴ*b) q r)ᴴ = shifted (Cᴴ*C) (bᴴ*b) q r := by
    simp [shifted,r]
  have h₂ : ((q:ℂ) • retainedError C v q)ᴴ = (q:ℂ) • retainedError C v q := by
    simp [retainedError]
  unfold sqF hs
  rw [h₁,h₂,right,left]

/-- B4 from the eigenvector equation alone. The direction need not be
a simple eigenvector, and minimality is unnecessary at this step. -/
theorem eigenvector_B4 (C : M 4 4) (v : M 4 1) (q : ℝ)
    (columns : ∀ i, (∑ a, Complex.normSq (C a i)) = 1/4)
    (unit : vᴴ*v = 1) (eigen : C*Cᴴ*v = (q:ℂ) • v) :
    cost (vᴴ*C) = q ∧
    (1-4*q)^2 * (spread (vᴴ*C))^2 ≤ 12*q^2 * sqF (retainedError C v q) := by
  let b := vᴴ*C
  let T := shifted (Cᴴ*C) (bᴴ*b) q ((1-(q:ℂ))/3)
  have eq : cost b = q := row_cost C v q unit eigen
  refine ⟨eq,?_⟩
  have d := diagonal_le_sqF T
  have tn : sqF T = q^2 * sqF (retainedError C v q) := shift_transfer C v q unit eigen
  rw [tn] at d
  have coord (i : Fin 4) : 12*(T i i).re = (1-4*q)*(pop b i-q) := by
    simp only [T, shifted, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,gram_diag,
      columns,Fin.sum_univ_one,Matrix.one_apply_eq,mul_one]
    simp [pop,Complex.mul_re]
    ring
  have total : 12^2 * (∑ i, (T i i).re^2) = (1-4*q)^2 * (∑ i, (pop b i-q)^2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_pow, ← mul_pow, coord]
  have var : (∑ i, (pop b i-q)^2) = 12*(spread b)^2 := by
    rw [← eq]
    linarith only [spread_eq b]
  rw [var] at total
  change (1-4*q)^2 * (spread b)^2 ≤ _
  linarith only [total,d]

end
end Birrell
