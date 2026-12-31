module

public import Birrell.EqualityUnitary
public import Birrell.TrineFrame

/-! A single unitary orbit for an ordered planar trine and its orthogonal
axis. The standard representative uses the rational matrices of the
attaining strategy in QutritExample. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

/-- Once the axis and two of the rays are matched, the common frame
operator determines the third ray. -/
theorem frame_unitary {Q R : M 3 3} {P S : Fin 3 → M 3 3}
    (h : TrineFrame Q P) (g : TrineFrame R S) :
    ∃ W : unitary (M 3 3), (W : M 3 3) * Q * (W : M 3 3)ᴴ = R ∧
      ∀ j, (W : M 3 3) * P j * (W : M 3 3)ᴴ = S j := by
  obtain ⟨W,hq,h0,h1⟩ := pair_unitary h.axis (h.rays 0) (h.rays 1)
    (h.orthogonal 0) (h.orthogonal 1) (h.overlap (by decide))
    g.axis (g.rays 0) (g.rays 1) (g.orthogonal 0) (g.orthogonal 1) (g.overlap (by decide))
  have unit : (W : M 3 3) * (W : M 3 3)ᴴ = 1 := W.property.2
  have sum : (W : M 3 3) * frameSum P * (W : M 3 3)ᴴ = frameSum S := by
    rw [h.total, g.total, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.sub_mul, unit, hq]
  simp only [frameSum, Fin.sum_univ_three, Matrix.mul_add, Matrix.add_mul, h0, h1] at sum
  refine ⟨W,hq,?_⟩
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact add_left_cancel sum

/-- Projection onto the all-ones direction. -/
def trineAxis : M 3 3 := of fun _ _ => 1/3

/-- Projection onto the difference of the other two coordinate vectors. -/
def trineRay (j : Fin 3) : M 3 3 := of fun a b =>
  if a = j ∨ b = j then 0 else if a = b then 1/2 else -(1/2)

/-- The trine letter paired with the axis on question j. -/
def trineState (j : Fin 3) := 1 - trineAxis - trineRay j

theorem standard_trine : TrineFrame trineAxis trineState := by
  suffices h : TrineFrame trineAxis trineRay from h.complement
  refine ⟨?_,?_,?_⟩
  · apply ray_of_projection
    · ext a b : 2
      simp [trineAxis]
    · ext a b : 2
      norm_num [trineAxis,Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [trineAxis, Matrix.trace, Fin.sum_univ_three]
  · intro j
    apply ray_of_projection
    · ext a b : 2
      simp [trineRay,or_comm,eq_comm]
    · ext a b : 2
      fin_cases j <;> fin_cases a <;> fin_cases b <;>
        norm_num [trineRay, Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j <;> norm_num [trineRay, Matrix.trace, Fin.sum_univ_three]
  · ext a b : 2
    fin_cases a <;> fin_cases b <;>
      norm_num [frameSum, trineRay, trineAxis, Fin.sum_univ_three, Matrix.one_apply]

end
end Birrell
