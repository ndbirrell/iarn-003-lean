module

public import Birrell.SixDelete
public import Birrell.SixMany
public import Birrell.SixThree

@[expose] public section
set_option autoImplicit false
namespace Birrell.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {γ M V : ℝ} {π : Fin D → ℝ}

/-- The strict test compares the actual unrestricted optimum with the
best Theorem 1 lottery that assigns zero weight to rank three. -/
theorem deletion_test (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D) (hg : 0 ≤ γ) :
    (∃ V ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ withoutThree d γ π V,
      s < optimum (game d γ) π 0 V) ↔
      (1/8)/(7/8-Phi (game d γ) 2 0) < nextPr π hD/low π hD := by
  refine Iff.trans ?_ (vertex_criterion dim hp hD hg)
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨v,hv,h _ (delete_maximum dim hp hD hg hv.1).1⟩
  · rintro ⟨v,hv,h⟩
    exact ⟨v,hv,fun _ hs => ((delete_maximum dim hp hD hg hv.1).2 hs).trans_lt h⟩

/-- Paper 2, Corollary 6. In the order of the given auxiliary prior,
p and q are the first two probabilities. The scalar a is the actual
zero-cost plane optimum of this game. -/
theorem corollary6 (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D) (hg : 0 < γ) :
    let p := low π hD
    let q := nextPr π hD
    let a := Phi (game d γ) 2 0
    let g := optimum (game d γ) π 0
    LeastEnvelope a p q g ∧
    (∀ V ∈ Set.Icc (0:ℝ) 1, g V = hullValue a p q V ∧ (p+q ≤ V → g V = 1)) ∧
    ((∃ V ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ withoutThree d γ π V, s < g V) ↔
      (1/8)/(7/8-a) < q/p) ∧
    (∀ V ∈ Set.Icc (0:ℝ) 1, let θ := min 1 ((D:ℝ)*V/2)
      optimum (game d γ) (uniform D) 0 V = (1-θ)*a+θ) :=
  ⟨zero_least dim hp hD hg.le,
    fun _ hv => ⟨zero_formula dim hp hD hg.le hv,zero_tail dim hp hD hg.le hv⟩,
    deletion_test dim hp hD hg.le,fun _ hv => uniform_zero dim hD hg.le hv⟩

/-- Paper 2, Proposition 7. The three-dimensional threshold includes
the endpoint V = 1. The formula with division applies only below it. -/
theorem proposition7 (dim : d = D+2) (hp : Prior π) (hg : 0 < γ)
    (hm : M ∈ Set.Icc (0:ℝ) 1) (hv : V ∈ Set.Icc (0:ℝ) 1) :
    (d = 3 →
      (V < 1 → optimum (game d γ) π M V =
        (1-V)*Phi (game d γ) 2 (min 1 (M/(1-V))) + (7/8)*V) ∧
      (optimum (game d γ) π M V = 7/8 ↔ 1 ≤ 4*M+V)) ∧
    (∀ hD : 2 ≤ D,
      (optimum (game d γ) π M V = 1 ↔
        max 0 (max ((2-4*M)*low π hD) (low π hD+(1-4*M)*nextPr π hD)) ≤ V) ∧
      (optimum (game d γ) (uniform D) M V = 1 ↔ 2 ≤ 4*M+D*V)) := by
  refine ⟨?_,fun hD => proposition7_many dim hp hD hg hm hv⟩
  intro hd
  have e : D=1 := by omega
  subst D
  subst d
  exact proposition7_three hp hg hm hv

end
end Birrell.Six
