module

public import Birrell.CalExamples
public import Birrell.CalSpectral
public import Birrell.CalMoments

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}

/-- A measured Hermitian failure effect can be checked by counting
the eigenvalues below the promised sensitivity, with multiplicity. -/
theorem certified_iff {Z : M n n} (hd : d ≤ n) (he : Z.PosSemidef) :
    Certified d κ Z ↔ lowCount he.isHermitian κ ≤ d :=
  spectral_criterion hd he

/-- The audit designed for rank three has an actual low eigenspace
of dimension four in the coherent example. -/
theorem coherent_failure :
    let t := Real.sqrt (1/5)
    let Z := Ex.flag 5 t
    ∃ he : Z.PosSemidef,
      lowCount he.isHermitian 0.8 = 4 ∧
      (∀ i : Fin 8, 3 ≤ i.val → (Z i i).re = 0.8) ∧ Z *ᵥ Ex.w 5 t = 0 ∧
      ¬ Certified 3 0.8 Z ∧ Ex.Witness 5 t (7/8) (1/4) ∧
      audited.K (7/8) < 0.999930742 ∧
      missRate audited (7/8) 1000000 < 3/(10:ℝ)^28 := by
  intro t Z
  obtain ⟨r,k,b,_,a,u,z,f⟩ := coherent_game
  have e : lowCount b.1.isHermitian 0.8 = 4 := by
    rw [projector_low b.1.isHermitian r (by norm_num) (by norm_num),k]
  exact ⟨b.1,e,a,u,z,f,audited_moment,blind_miss.trans_eq (by norm_num)⟩

end
end Birrell.Cal
