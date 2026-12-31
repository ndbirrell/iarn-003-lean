module

public import Birrell.ExModel

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Att
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- Undo the uniform prior in the four columns. -/
def letters {d : ℕ} (A : M d 4) (i : Fin 4) := (4:ℂ) • pureLetters A i

/-- Physical pure realisation in a specified dimension. -/
def PureTrial (d : ℕ) (ν : Budget) (k : Count) (e c p l : ℝ) : Prop :=
  ∃ (A : M d 4) (P : M d d) (O : Fin 3 → M d d) (D : Fin 4 → M d d),
    WeightedFour A ∧ IsStarProjection P ∧ P.rank = 2 ∧
    (∀ j, BinaryObservable (O j)) ∧ valid k D ∧
    (ν = .cap → ∀ i, 1-(P*letters A i).trace.re ≤ e) ∧
    c = paperCost P (letters A) ∧ p = success O (letters A) ∧ l = matchLoss (letters A) D

def records (d : ℕ) (ν : Budget) (k : Count) (e : ℝ) :=
  {z : ℝ × ℝ × ℝ | PureTrial d ν k e z.1 z.2.1 z.2.2}

end
end Birrell.Decode.Att
