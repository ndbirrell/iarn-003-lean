module

public import Birrell.QutritDecoding

/-! Unitary equivalence of two qutrit rays and a common orthogonal ray.
The two nonorthogonal columns are phased to give real overlap 1/2.
The resulting common Gram matrix is invertible. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

private theorem one_entry (C : M 1 1) : C = C.trace • (1 : M 1 1) := by
  ext i j : 2
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [Matrix.trace]

private theorem sandwich (u : M 3 1) (X : M 3 3) :
    uᴴ * X * u = (u * uᴴ * X).trace • (1 : M 1 1) := by
  rw [one_entry (uᴴ * X * u), trace_mul_comm, ← Matrix.mul_assoc]

private theorem conjugate_ray {B : M 3 3} (h : RayProjector B) (X : M 3 3) :
    B * X * B = (B * X).trace • B := by
  obtain ⟨u,_,rfl⟩ := h
  rw [← Matrix.mul_assoc _ u uᴴ, Matrix.mul_assoc u uᴴ, Matrix.mul_assoc u (uᴴ * X),
    sandwich, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc u uᴴ X]

/-- Choose a representative of the last ray by projecting the second
column onto it and normalising. This fixes its phase as well as its norm. -/
private theorem phased_columns {Q A B : M 3 3}
    (hq : RayProjector Q) (ha : RayProjector A) (hb : RayProjector B)
    (hqa : Q*A = 0) (hqb : Q*B = 0) (hab : (A*B).trace = 1/4) :
    ∃ q a b : M 3 1, q*qᴴ = Q ∧ a*aᴴ = A ∧ b*bᴴ = B ∧
      qᴴ*q = 1 ∧ aᴴ*a = 1 ∧ bᴴ*b = 1 ∧ qᴴ*a = 0 ∧ qᴴ*b = 0 ∧
      aᴴ*b = (1/2 : ℂ) • (1 : M 1 1) := by
  obtain ⟨q,uq,eq⟩ := hq
  obtain ⟨a,ua,ea⟩ := ha
  let b := (2 : ℂ) • (B*a)
  have hq' : qᴴ * Q = qᴴ := by rw [eq, ← Matrix.mul_assoc, uq, Matrix.one_mul]
  have ha' : A * a = a := by rw [ea, Matrix.mul_assoc, ua, Matrix.mul_one]
  have h : aᴴ * B * a = (1/4 : ℂ) • (1 : M 1 1) := by rw [sandwich, ← ea, hab]
  refine ⟨q,a,b,eq.symm,ea.symm,?_,uq,ua,?_,?_,?_,?_⟩
  · unfold b
    rw [conjTranspose_smul, conjTranspose_mul, hb.psd.isHermitian.eq, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc B a, ← ea,
      conjugate_ray hb, trace_mul_comm, hab, smul_smul, smul_smul]
    norm_num
  · unfold b
    rw [conjTranspose_smul, conjTranspose_mul, hb.psd.isHermitian.eq, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc aᴴ B, hb.square, h,
      smul_smul, smul_smul]
    norm_num
  · calc
      qᴴ * a = (qᴴ * Q) * (A * a) := by rw [hq',ha']
      _ = 0 := by rw [← Matrix.mul_assoc, Matrix.mul_assoc qᴴ, hqa, Matrix.mul_zero,
        Matrix.zero_mul]
  · unfold b
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← hq', Matrix.mul_assoc qᴴ Q, hqb,
      Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  · unfold b
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, h, smul_smul]
    norm_num

private def packed (q a b : M 3 1) : M 3 3 :=
  Matrix.of fun i j => ![q,a,b] j i 0

private def pairGram : M 3 3 := !![1,0,0; 0,1,1/2; 0,1/2,1]

private theorem packed_gram {q a b : M 3 1} (uq : qᴴ*q = 1) (ua : aᴴ*a = 1)
    (ub : bᴴ*b = 1) (hqa : qᴴ*a = 0) (hqb : qᴴ*b = 0)
    (hab : aᴴ*b = (1/2 : ℂ) • (1 : M 1 1)) :
    (packed q a b)ᴴ * packed q a b = pairGram := by
  have haq : aᴴ*q = 0 := by simpa using congrArg Matrix.conjTranspose hqa
  have hbq : bᴴ*q = 0 := by simpa using congrArg Matrix.conjTranspose hqb
  have hba : bᴴ*a = (1/2 : ℂ) • (1 : M 1 1) := by
    simpa using congrArg Matrix.conjTranspose hab
  ext i j : 2
  change ((![q,a,b] i)ᴴ * ![q,a,b] j) 0 0 = pairGram i j
  fin_cases i <;> fin_cases j <;> simp [pairGram,uq,ua,ub,hqa,hqb,haq,hbq,hab,hba]

private theorem gram_transport {X Y : M 3 3} (hx : Xᴴ * X = pairGram)
    (hy : Yᴴ * Y = pairGram) : ∃ W : unitary (M 3 3), (W : M 3 3) * X = Y := by
  have hd : pairGram.det ≠ 0 := by norm_num [pairGram, Matrix.det_fin_three]
  have inv : IsUnit X.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact hd (by rw [← hx, Matrix.det_mul,h,mul_zero])
  have e := Matrix.mul_nonsing_inv X inv
  let W := Y * X⁻¹
  have left : Wᴴ * W = 1 := by
    unfold W
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Yᴴ, hy, ← hx,
      ← Matrix.mul_assoc _ Xᴴ, ← conjTranspose_mul, e, conjTranspose_one, Matrix.one_mul, e]
  refine ⟨⟨W,left,mul_eq_one_comm.mp left⟩,?_⟩
  change Y * X⁻¹ * X = Y
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul X inv, Matrix.mul_one]

/-- The overlap fixes the relative geometry of the rays. Orthogonality
to the first ray leaves no freedom beyond a common unitary. -/
theorem pair_unitary {Q A B R C D : M 3 3}
    (hq : RayProjector Q) (ha : RayProjector A) (hb : RayProjector B)
    (hqa : Q*A = 0) (hqb : Q*B = 0) (hab : (A*B).trace = 1/4)
    (hr : RayProjector R) (hc : RayProjector C) (hd : RayProjector D)
    (hrc : R*C = 0) (hrd : R*D = 0) (hcd : (C*D).trace = 1/4) :
    ∃ W : unitary (M 3 3), (W : M 3 3) * Q * (W : M 3 3)ᴴ = R ∧
      (W : M 3 3) * A * (W : M 3 3)ᴴ = C ∧ (W : M 3 3) * B * (W : M 3 3)ᴴ = D := by
  obtain ⟨q,a,b,eq,ea,eb,uq,ua,ub,qa,qb,ab⟩ := phased_columns hq ha hb hqa hqb hab
  obtain ⟨r,c,d,er,ec,ed,ur,uc,ud,rc,rd,cd⟩ := phased_columns hr hc hd hrc hrd hcd
  obtain ⟨W,h⟩ := gram_transport (packed_gram uq ua ub qa qb ab) (packed_gram ur uc ud rc rd cd)
  let V : M 3 3 := W
  have col (j : Fin 3) : V * ![q,a,b] j = ![r,c,d] j := by
    ext i k : 2
    rw [Subsingleton.elim k 0]
    exact congrArg (fun X : M 3 3 => X i j) h
  have proj (x y : M 3 1) (hxy : V*x=y) : V * (x * xᴴ) * Vᴴ = y*yᴴ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc, ← conjTranspose_mul, hxy]
  refine ⟨W,?_,?_,?_⟩
  · rw [← eq, ← er]
    exact proj q r (col 0)
  · rw [← ea, ← ec]
    exact proj a c (col 1)
  · rw [← eb, ← ed]
    exact proj b d (col 2)

end
end Birrell
