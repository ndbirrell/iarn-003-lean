module

public import Birrell.QutritDecoding

/-! Support consequences of zero trace pairing and rank-one compression.
These lemmas allow arbitrary mixed states and positive measurement effects. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

theorem psd_trace_nonneg {A B : M 3 3} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A*B).trace.re := by
  obtain ⟨D,hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  rw [hd,star_eq_conjTranspose,← Matrix.mul_assoc,trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (ha.mul_mul_conjTranspose_same D).trace_nonneg).1

/-- Positive operators with zero real trace pairing have orthogonal supports. -/
theorem psd_trace_zero {A B : M 3 3} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : (A*B).trace.re = 0) : A*B = 0 := by
  obtain ⟨D,hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  rw [star_eq_conjTranspose] at hd
  rw [hd,← Matrix.mul_assoc,trace_mul_comm, ← Matrix.mul_assoc] at h
  have htr : (D * A * Dᴴ).trace = 0 :=
    Complex.ext h (Complex.nonneg_iff.mp (ha.mul_mul_conjTranspose_same D).trace_nonneg).2.symm
  obtain ⟨C,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [star_eq_conjTranspose] at hc
  have hz : C * Dᴴ = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc D Cᴴ, ← hc, htr]
  rw [hc,hd,← Matrix.mul_assoc,Matrix.mul_assoc Cᴴ C,hz,Matrix.mul_zero,Matrix.zero_mul]

/-- In dimension three a trace-one orthogonal projection is a pure state. -/
theorem ray_of_projection {P : M 3 3} (hh : P.IsHermitian) (hs : P*P=P)
    (ht : P.trace = 1) : RayProjector P := by
  let H := (2:ℂ) • P - 1
  have tr : H.trace = -1 := by
    norm_num [H,trace_sub,trace_smul,ht,trace_one]
  have full : Full H := by
    refine ⟨?_,?_,Or.inr tr⟩
    · show Hᴴ = H
      simp [H,hh.eq]
    · simp only [H,Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.one_mul, hs]
      module
  obtain ⟨v,e,he,hv,eq⟩ := full_column full
  refine ⟨v,hv,?_⟩
  rcases he with rfl|rfl
  · rw [Complex.ofReal_one,one_smul] at eq
    exact smul_right_injective (M := M 3 3) (by norm_num : (2:ℂ) ≠ 0)
      (sub_left_inj.mp eq)
  · have tv : (v*vᴴ).trace = 1 := RayProjector.tr ⟨v,hv,rfl⟩
    rw [eq] at tr
    norm_num [trace_smul,trace_sub,trace_one,tv] at tr

theorem ray_compress {P : M 3 3} (hp : RayProjector P) (X : M 3 3) :
    P*X*P = (P*X).trace • P := by
  obtain ⟨v,_,rfl⟩ := hp
  have e : vᴴ * X * v = (vᴴ * X * v).trace • (1 : M 1 1) := by
    ext i j : 2
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.trace]
  rw [Matrix.mul_assoc v vᴴ X, trace_mul_comm v, ← Matrix.mul_assoc _ v vᴴ,
    Matrix.mul_assoc v (vᴴ * X), e, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul]
  simp [trace_one]

theorem density_supported {P X : M 3 3} (hp : RayProjector P) (hx : Density X)
    (he : P*X=X) : X=P := by
  have e : X*P = X := by
    simpa only [conjTranspose_mul,hx.1.isHermitian.eq,hp.psd.isHermitian.eq] using
      congrArg Matrix.conjTranspose he
  have q := ray_compress hp X
  rwa [he,e,hx.2,one_smul] at q

end
end Birrell
