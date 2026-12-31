module

public import Birrell.ProjectorCost
public import Birrell.GramFrame
public import Birrell.ColumnPolar

/-! Four adapted coordinates from the spectral decomposition of the
letter Gram matrix. No assumption is made about the dimension of the
ambient finite space or the rank of the four columns. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι]

/-- Four equiprobable pure preparations. Each column of A is a state
vector divided by two. -/
def WeightedFour (A : Matrix ι (Fin 4) ℂ) : Prop :=
  ∀ i, (∑ a, Complex.normSq (A a i)) = 1/4

/-- The prior-weighted state associated to one column. -/
def pureLetters (A : Matrix ι (Fin 4) ℂ) (i : Fin 4) : Matrix ι ι ℂ :=
  of fun a c => A a i * star (A c i)

omit [Fintype ι] in
theorem pure_mean (A : Matrix ι (Fin 4) ℂ) :
    ∑ i, pureLetters A i = A * Aᴴ := by
  ext a c : 2
  simp [pureLetters, Matrix.sum_apply, Matrix.mul_apply]

theorem weighted_trace {A : Matrix ι (Fin 4) ℂ} (ha : WeightedFour A) (i : Fin 4) :
    (pureLetters A i).trace = 1/4 := by
  simp only [pureLetters, trace, diag_apply, Matrix.of_apply, Complex.star_def,
    Complex.mul_conj, ← Complex.ofReal_sum, ha i]
  norm_num

theorem mean_trace {A : Matrix ι (Fin 4) ℂ} (ha : WeightedFour A) :
    (A * Aᴴ).trace = 1 := by
  rw [← pure_mean, trace_sum]
  norm_num [weighted_trace ha]

/-- The preparation matrix C in the four-coordinate space has a diagonal
mean, with a smallest entry on the discarded summand. T recovers the
original columns and is isometric on their span. -/
structure FourFit (A : Matrix ι (Fin 4) ℂ) where
  C : Matrix Ix (Fin 4) ℂ
  T : Matrix ι Ix ℂ
  d : Ix → ℝ
  nonneg : ∀ i, 0 ≤ d i
  least : ∀ i, d (.inr 0) ≤ d i
  mean : C * Cᴴ = diagonalMean d
  recover : T * C = A
  iso : Tᴴ * T * C = C
  bound : ‖T‖ ≤ 1

/-- Construct the fit even for unnormalised input. The polar factor
vanishes on the padded directions. -/
theorem four_fit [DecidableEq ι] (A : Matrix ι (Fin 4) ℂ) : Nonempty (FourFit A) := by
  obtain ⟨V,d,vl,vr,g,hd,hm⟩ := gram_frame A
  obtain ⟨T,ht,ty,ts⟩ := column_polar (A * V) d hd g
  let D : Op := Matrix.diagonal fun i => (Real.sqrt (d i) : ℂ)
  have herm : Dᴴ = D := by simp [D]
  have sq : D * D = diagonalMean d := by
    unfold D diagonalMean
    rw [diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => by
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (hd i)])
  refine ⟨⟨D * Vᴴ,T,d,hd,hm,?_,?_,?_,ht⟩⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, herm, ← Matrix.mul_assoc,
      Matrix.mul_assoc D, vl, Matrix.mul_one, sq]
  · rw [← Matrix.mul_assoc, ty, Matrix.mul_assoc, vr, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, ts]

namespace FourFit
variable {A : Matrix ι (Fin 4) ℂ} (f : FourFit A)

def U : M 3 4 := f.C.submatrix Sum.inl id
def b : M 1 4 := f.C.submatrix Sum.inr id

theorem gram : f.Cᴴ * f.C = Aᴴ * A := by
  have e : (f.T * f.C)ᴴ * (f.T * f.C) = f.Cᴴ * f.C := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc f.Tᴴ, f.iso]
  rw [f.recover] at e
  exact e.symm

theorem transport_mean : A * Aᴴ = f.T * diagonalMean f.d * f.Tᴴ := by
  rw [← f.mean, ← Matrix.mul_assoc, f.recover, Matrix.mul_assoc, ← conjTranspose_mul, f.recover]

theorem iso_mean : f.Tᴴ * f.T * diagonalMean f.d = diagonalMean f.d := by
  rw [← f.mean, ← Matrix.mul_assoc, f.iso]

theorem sum_one (ha : WeightedFour A) : ∑ i, f.d i = 1 := by
  have e : (diagonalMean f.d).trace = 1 := by
    rw [← f.mean, trace_mul_comm, f.gram, trace_mul_comm, mean_trace ha]
  simpa [diagonalMean, trace_diagonal, Complex.re_sum] using congrArg Complex.re e

theorem cross : f.U * f.bᴴ = 0 := by
  have block : f.U * f.bᴴ = (f.C * f.Cᴴ).submatrix Sum.inl Sum.inr := by
    rw [U, b, conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id]
  rw [block, f.mean]
  ext i j : 2
  simp [diagonalMean]

theorem cost_eq : cost f.b = f.d (.inr 0) := by
  have e := congrArg (fun B : Op => (B (.inr 0) (.inr 0)).re) f.mean
  rw [cost_sum]
  simpa [b, diagonalMean, Matrix.mul_apply, Complex.re_sum, Complex.star_def,
    Complex.mul_conj] using e

theorem columns (ha : WeightedFour A) : UnitColumns f.U f.b := by
  intro i
  have e := congrArg (fun B : M 4 4 => (B i i).re) f.gram
  simpa [U,b,Matrix.mul_apply,Complex.star_def,Complex.re_sum,
    ← Complex.normSq_eq_conj_mul_self,Fintype.sum_sum_type,Fin.sum_univ_one,ha i] using e

end FourFit
end
end Birrell
