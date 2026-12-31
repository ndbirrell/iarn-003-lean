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
local notation "Vec" => EuclideanSpace ℂ ι
local notation "Mat" => Matrix ι ι ℂ
local notation "op" => Matrix.toEuclideanCLM (𝕜:=ℂ)

variable {n : ℕ}

def extended (ι : Type) [DecidableEq ι] (R : M n n) :=
  blockDiagonal (fun _ : ι => R)

/-- Reduced density matrix of a pure state on the signal and an
inaccessible purifying register. -/
def reducedState (ψ : EuclideanSpace ℂ (Fin n × ι)) : M n n :=
  let W : Matrix (Fin n) ι ℂ := Matrix.of fun i k => ψ (i,k)
  W*Wᴴ

theorem extended_proj {R : M n n} (r : IsStarProjection R) :
    IsStarProjection (extended ι R) := by
  constructor
  · change extended ι R * extended ι R = _
    rw [extended,← blockDiagonal_mul]
    simp only [show R*R=R from r.isIdempotentElem]
  · change (extended ι R)ᴴ = _
    rw [extended,blockDiagonal_conjTranspose]
    simp only [show Rᴴ=R from r.isSelfAdjoint]

theorem reduced_trace (E : M n n) (v : EuclideanSpace ℂ (Fin n × ι)) :
    (E*reducedState v).trace = ⟪v, op (extended ι E) v⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,ofLp_toEuclideanCLM,
    reducedState,trace,← Matrix.mul_assoc,Matrix.diag_apply,Matrix.mul_apply,
    conjTranspose_apply,of_apply,mulVec,dotProduct,Fintype.sum_prod_type,
    Pi.star_apply,extended,blockDiagonal_apply',ite_mul,zero_mul]
  simp

theorem reduced_density {v : EuclideanSpace ℂ (Fin n × ι)} (unit : ‖v‖=1) :
    Density (reducedState v) := by
  refine ⟨posSemidef_self_mul_conjTranspose _,?_⟩
  rw [← Matrix.one_mul (reducedState v),reduced_trace,show extended ι (1 : M n n)=1 from
    blockDiagonal_one,map_one]
  change ⟪v,v⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K,unit]
  norm_num

theorem reduced_exterior {v : EuclideanSpace ℂ (Fin n × ι)} {R : M n n}
    (r : IsStarProjection R) (unit : ‖v‖=1) :
    projectorCost R (reducedState v) = ‖op (1-extended ι R) v‖^2 := by
  have e : extended ι (1-R)=1-extended ι R := by
    change blockDiagonal ((1 : ι → M n n) - fun _ => R) = _
    rw [blockDiagonal_sub,blockDiagonal_one]
    rfl
  let Q := 1-extended ι R
  have proj : IsStarProjection Q := (extended_proj r).one_sub
  have f : op Q (op Q v) = op Q v := by
    change (op Q * op Q) v = _
    rw [← map_mul,show Q*Q=Q from proj.isIdempotentElem]
  have s : ⟪op Q v, op Q v⟫_ℂ = ⟪v, op Q (op Q v)⟫_ℂ :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (show Q.IsHermitian from proj.isSelfAdjoint)) v _
  rw [Ten.exterior (reduced_density unit),reduced_trace,e,← f,← s,f]
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) (op Q v)).symm

end
end Birrell.Cal
