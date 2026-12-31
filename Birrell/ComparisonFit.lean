module

public import Birrell.ComparisonGame

/-! Comparison constructions in Appendix B. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

theorem embed_four (hc : 4 ≤ Fintype.card ι) :
    ∃ J : Matrix ι (Fin 4) ℂ, Jᴴ * J = 1 := by
  let e : Fin 4 ↪ ι := Classical.choice (Function.Embedding.nonempty_of_card_le
    (by simpa using hc))
  refine ⟨(1 : Mat).submatrix id e, ?_⟩
  rw [conjTranspose_submatrix, ← submatrix_mul _ _ e id e Function.bijective_id,
    conjTranspose_one, Matrix.one_mul]
  ext i j
  simp [Matrix.one_apply]

theorem diagonal_fit {d : Fin 4 → ℝ} {ρ : Fin 4 → Mat} {J : Matrix ι (Fin 4) ℂ}
    (hc : 4 ≤ Fintype.card ι) (hj : Jᴴ * J = 1) (hn : 0 ≤ d 0)
    (hm : ∀ i, d 0 ≤ d i) (hs : ∑ i, d i = 1)
    (he : meanState ρ = J * Matrix.diagonal (fun i => (d i : ℂ)) * Jᴴ) :
    BestThree ρ (d 0) := by
  let f : Ix ≃ Fin 4 := Fintype.equivOfCardEq (by simp [Ix])
  let e := f.trans (Equiv.swap (f (.inr 0)) 0)
  have ek : e (.inr 0) = 0 := Equiv.swap_apply_left _ _
  let T := J.submatrix id e
  let a := fun i => d (e i)
  have ht : Tᴴ * T = 1 := by
    unfold T
    rw [conjTranspose_submatrix,← submatrix_mul _ _ e id e Function.bijective_id,
      hj, submatrix_one_equiv]
  have norm : ‖T‖ ≤ 1 := by
    have eq := Matrix.l2_opNorm_conjTranspose_mul_self T
    rw [ht,norm_one] at eq
    nlinarith
  have calcMean : meanState ρ = T * diagonalMean a * Tᴴ := by
    let D := Matrix.diagonal (fun i => (d i : ℂ))
    have hd : diagonalMean a = D.submatrix e e := by
      unfold D; rw [submatrix_diagonal_equiv]; rfl
    rw [he,hd]
    unfold T
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
    rfl
  have az : a (.inr 0) = d 0 := by simp only [a,ek]
  have low : 0 ≤ a (.inr 0) := az.symm ▸ hn
  have least : ∀ i, a (.inr 0) ≤ a i := fun i => az.trans_le (hm (e i))
  have sum : ∑ i, a i = 1 := (Equiv.sum_comp e d).trans hs
  obtain ⟨P,hp,hr,_,hcost⟩ := minimum_three norm low least sum
    (by rw [ht,Matrix.one_mul]) (by omega)
  constructor
  · refine ⟨P,hp,hr,?_⟩
    rw [paper_cost_eq,calcMean,hcost,az]
  · rintro _ ⟨R,hR,hrR,rfl⟩
    rw [paper_cost_eq,calcMean,← az]
    exact projector_cost_bound norm low least sum hR hrR.le

end
end Birrell
