module

public import Birrell.Paper2Statement

/-! A quadratic-form certificate for the second parity of Theorem 3.
D is the sum of the other two projectors. For a negative eigenvalue -r
of D - vvᴴ, scale an eigenvector y so that vᴴy = 1, and put z = Dy.
This avoids taking the inverse of a shifted Gram matrix. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {A D : M 3 3} {v y : M 3 1} {t r : ℝ}

theorem moment_identity (hA : A = D + v*vᴴ) (hd : D.IsHermitian)
    (hv : vᴴ * v = 1) (hy : vᴴ * y = 1)
    (he : D * y = v - (r:ℂ) • y) (t : ℝ) :
    let z := D * y
    zᴴ * ((t:ℂ) • (1 : M 3 3) - A) * z +
      (r:ℂ) • (yᴴ * (D * ((t:ℂ) • (1 : M 3 3) - D)) * y) =
      ((t + (3-t)*r - 2*r^2 : ℝ) : ℂ) • (1 : M 1 1) - vᴴ * A * v := by
  let z := D * y
  let C := (t:ℂ) • (1 : M 3 3) - D
  have yz : yᴴ * D = zᴴ := by rw [show z = D * y from rfl, conjTranspose_mul, hd.eq]
  have ez : z = v - (r:ℂ) • y := he
  have yv : yᴴ * v = 1 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_one] using
      congrArg Matrix.conjTranspose hy
  have vz : vᴴ * z = ((1:ℂ) - r) • (1 : M 1 1) := by
    rw [ez, Matrix.mul_sub, Matrix.mul_smul, hv, hy, sub_smul, one_smul]
  have zv : zᴴ * v = ((1:ℂ) - r) • (1 : M 1 1) := by
    rw [ez, conjTranspose_sub, conjTranspose_smul, Matrix.sub_mul, Matrix.smul_mul,
      hv, yv, sub_smul, one_smul]
    simp
  have zd : zᴴ * D * v = vᴴ * D * v - (r:ℂ) • (zᴴ * v) := by
    conv_lhs => rw [ez, conjTranspose_sub, conjTranspose_smul, Matrix.sub_mul,
      Matrix.smul_mul, yz, Matrix.sub_mul, Matrix.smul_mul]
    simp
  have hC : (t:ℂ) • (1 : M 3 3) - A = C - v*vᴴ := by rw [hA, sub_add_eq_sub_sub]
  have hp : zᴴ * (v*vᴴ) * z = ((1:ℂ) - r)^2 • (1 : M 1 1) := by
    rw [← Matrix.mul_assoc zᴴ v, Matrix.mul_assoc (zᴴ * v) vᴴ, zv, vz, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, sq]
  have hvd : vᴴ * A * v = vᴴ * D * v + 1 := by
    rw [hA, Matrix.mul_add, ← Matrix.mul_assoc vᴴ v, hv, Matrix.one_mul, Matrix.add_mul, hv]
  change zᴴ * _ * z + _ = _
  rw [hC, Matrix.mul_sub, Matrix.sub_mul, hp, ← Matrix.mul_assoc yᴴ D, yz,
    sub_add_eq_add_sub, ← Matrix.mul_smul, ← Matrix.mul_add,
    show z + (r:ℂ) • y = v from eq_sub_iff_add_eq.mp ez, hvd]
  unfold C
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul,
    Matrix.smul_mul, zd, zv]
  push_cast
  module

/-- Nonnegativity of each of the two terms in the identity. -/
theorem moment_bound_normalized (hA : A = D + v*vᴴ) (hd : D.PosSemidef)
    (ht : ((t:ℂ) • (1 : M 3 3) - A).PosSemidef)
    (hv : vᴴ * v = 1) (hr : 0 ≤ r) (hy : vᴴ * y = 1)
    (he : D * y = v - (r:ℂ) • y) :
    (A * (v*vᴴ)).trace.re ≤ t + (3-t)*r - 2*r^2 := by
  have hc : 0 ≤ (t:ℂ) • (1 : M 3 3) - D := by
    have q := add_nonneg ht.nonneg (posSemidef_self_mul_conjTranspose v).nonneg
    rwa [hA, sub_add_eq_sub_sub, sub_add_cancel] at q
  have comm : Commute D ((t:ℂ) • (1 : M 3 3) - D) := by
    rw [Commute, SemiconjBy, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have hprod := (Commute.mul_nonneg hd.nonneg hc comm).posSemidef
  have q := (ht.conjTranspose_mul_mul_same (D * y)).add
    ((hprod.conjTranspose_mul_mul_same y).smul (Complex.zero_le_real.mpr hr))
  rw [moment_identity hA hd.isHermitian hv hy he t] at q
  have q0 := (Complex.nonneg_iff.mp (q.diag_nonneg (i := 0))).1
  rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  simpa [trace, Fin.sum_univ_one, sub_nonneg, sq, Complex.mul_re] using q0

/-- An eigenvector for a strictly negative eigenvalue cannot be
orthogonal to v, since D is positive semidefinite. -/
theorem normalize_negative (hd : D.PosSemidef) (hr : 0 < r)
    (unit : yᴴ * y = 1) (hy : (D - v*vᴴ) * y = (-r:ℂ) • y) :
    ∃ b : M 3 1, vᴴ * b = 1 ∧ D * b = v - (r:ℂ) • b := by
  let c := (vᴴ * y) 0 0
  have e : vᴴ * y = c • (1 : M 1 1) := by
    ext i k : 2
    rw [Subsingleton.elim i 0,Subsingleton.elim k 0]
    simp [c]
  have h : c ≠ 0 := by
    intro h0
    have q := hd.conjTranspose_mul_mul_same y
    rw [Matrix.sub_mul, Matrix.mul_assoc v vᴴ, e, h0, zero_smul, Matrix.mul_zero,
      sub_zero] at hy
    rw [Matrix.mul_assoc, hy, Matrix.mul_smul, unit] at q
    have bad := (Complex.nonneg_iff.mp (q.diag_nonneg (i := 0))).1
    simp at bad
    linarith
  let b := c⁻¹ • y
  have hb : vᴴ * b = 1 := by
    rw [show b = c⁻¹ • y from rfl, Matrix.mul_smul, e, inv_smul_smul₀ h]
  have ev : (D - v*vᴴ) * b = (-r:ℂ) • b := by
    unfold b
    rw [Matrix.mul_smul, hy, smul_comm]
  rw [Matrix.sub_mul, Matrix.mul_assoc v vᴴ, hb, Matrix.mul_one] at ev
  exact ⟨b, hb, by rw [sub_eq_iff_eq_add.mp ev]; module⟩

/-- The second-parity moment estimate, written as an overlap with A.
If the least eigenvalue is nonnegative we can use the trivial upper bound t. -/
theorem column_moment (hA : A = D + v*vᴴ) (hd : D.PosSemidef)
    (ht : ((t:ℂ) • (1 : M 3 3) - A).PosSemidef)
    (hv : vᴴ * v = 1) {l : ℝ} (unit : yᴴ * y = 1)
    (ev : (A - (2:ℂ) • (v*vᴴ)) * y = (l:ℂ) • y) :
    let r := max (-l) 0
    (A * (v*vᴴ)).trace.re ≤ t + (3-t)*r - 2*r^2 := by
  by_cases h : l < 0
  · have hn : 0 < -l := neg_pos.mpr h
    have eq : A - (2:ℂ) • (v*vᴴ) = D - v*vᴴ := by rw [hA]; module
    rw [eq] at ev
    obtain ⟨b,hb,he⟩ := normalize_negative (v := v) hd hn unit (by simpa using ev)
    dsimp only
    rw [max_eq_left hn.le]
    exact moment_bound_normalized hA hd ht hv hn.le hb he
  · have p := ht.conjTranspose_mul_mul_same v
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul,
      Matrix.smul_mul, hv] at p
    have q := (Complex.nonneg_iff.mp (p.diag_nonneg (i := 0))).1
    dsimp only
    rw [max_eq_right (neg_nonpos.mpr (le_of_not_gt h)),
      ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    simpa [trace, Fin.sum_univ_one, sub_nonneg] using q

end
end Birrell
