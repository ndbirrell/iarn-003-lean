module

public import Birrell.TenResults
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "dynMap" => Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=ι)

variable {H R : (Matrix ι ι ℂ)} {ψ : ℝ → (EuclideanSpace ℂ ι)} {u : ℝ}

private theorem block_split (r : IsStarProjection R) (v : (EuclideanSpace ℂ ι)) :
    dynMap (1-R) ((-Complex.I) • dynMap H v) =
      (-Complex.I) • dynMap ((1-R)*H*(1-R)) (dynMap (1-R) v) +
      (-Complex.I) • dynMap ((1-R)*H*R) v := by
  have split : (1-R)*H = (1-R)*H*(1-R)*(1-R) + (1-R)*H*R := by
    rw [Matrix.mul_assoc _ (1-R) (1-R),show (1-R)*(1-R)=1-R from r.one_sub.isIdempotentElem,
      Matrix.mul_sub,Matrix.mul_one,sub_add_cancel]
  rw [map_smul]
  change _ • (dynMap (1-R) * dynMap H) v = _
  conv_lhs => rw [← map_mul,split,map_add,map_mul]
  exact smul_add (-Complex.I) _ _

/-- The diagonal Hamiltonian on the exterior contributes zero to the
real derivative. Only the cross block enters the rate of population change. -/
theorem exterior_speed (r : IsStarProjection R) (h : H.IsHermitian)
    (evol : HasDerivAt ψ ((-Complex.I) • dynMap H (ψ u)) u) (normed : ‖ψ u‖ = 1) :
    ∃ y : ℝ, HasDerivAt (fun t => ‖dynMap (1-R) (ψ t)‖^2) (2*y) u ∧
      |y| ≤ ‖dynMap (1-R) (ψ u)‖ * ‖((1-R)*H*R : (Matrix ι ι ℂ))‖ := by
  let : InnerProductSpace ℝ (EuclideanSpace ℂ ι) := InnerProductSpace.rclikeToReal ℂ _
  let x := dynMap (1-R) (ψ u)
  let K := (1-R)*H*(1-R)
  have kh : K.IsHermitian := by
    change Kᴴ = K
    unfold K
    rw [conjTranspose_mul,conjTranspose_mul,h.eq,show (1-R)ᴴ=1-R from r.one_sub.isSelfAdjoint,
      Matrix.mul_assoc]
  have im : (⟪x, dynMap K x⟫_ℂ).im = 0 :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr kh).im_inner_self_apply x
  have orth : ⟪x, (-Complex.I) • dynMap K x⟫_ℝ = 0 := by
    change (⟪x, (-Complex.I) • dynMap K x⟫_ℂ).re=0
    rw [inner_smul_right]
    simp [Complex.mul_re,im]
  have p : HasDerivAt (fun t => dynMap (1-R) (ψ t)) (dynMap (1-R) ((-Complex.I) • dynMap H (ψ u))) u :=
    ((dynMap (1-R)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u evol
  rw [block_split r] at p
  let b := (-Complex.I) • dynMap ((1-R)*H*R) (ψ u)
  refine ⟨⟪x, b⟫_ℝ,?_,?_⟩
  · have a := p.norm_sq
    rw [inner_add_right,orth,zero_add] at a
    exact a
  · refine (abs_real_inner_le_norm x b).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    unfold b
    rw [norm_smul,norm_neg,Complex.norm_I,one_mul]
    simpa only [normed,mul_one,l2_opNorm_toEuclideanCLM] using
      (dynMap ((1-R)*H*R)).le_opNorm (ψ u)



end
end Birrell.Cal
