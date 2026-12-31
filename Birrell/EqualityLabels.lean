module

public import Birrell.QutritDecoding

/-! Translate a distinguished input to zero. The corresponding flips of
the requested binary answers preserve both the score and admissibility. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

/-- Translation by k in the two-bit input group. -/
def relabel (k : Fin 4) : Equiv.Perm (Fin 4) :=
  let f : Fin 4 → Fin 4 :=
    ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] k
  have inv : Function.Involutive f := by
    intro i
    unfold f
    fin_cases k <;> fin_cases i <;> rfl
  ⟨f,f,inv,inv⟩

/-- The negative signs of input k, ordered by first bit, second bit, parity. -/
def swapAnswer (k : Fin 4) (j : Fin 3) : Bool :=
  ![![false,false,false], ![false,true,true], ![true,false,true], ![true,true,false]] k j

def orient (k : Fin 4) (E F : Fin 3 → M 3 3) (j : Fin 3) :=
  if swapAnswer k j then F j else E j

theorem relabel_zero (k : Fin 4) : relabel k 0 = k := by
  fin_cases k <;> rfl

theorem relabel_involution (k i : Fin 4) : relabel k (relabel k i) = i :=
  (relabel k).left_inv i

theorem orient_involution (k : Fin 4) (E F : Fin 3 → M 3 3) :
    orient k (orient k E F) (orient k F E) = E := by
  funext j
  cases h : swapAnswer k j <;> simp [orient,h]

theorem orient_effects (k : Fin 4) {E F : Fin 3 → M 3 3}
    (he : ∀ j, BinaryEffects (E j) (F j)) (j : Fin 3) :
    BinaryEffects (orient k E F j) (orient k F E j) := by
  cases h : swapAnswer k j <;> simp only [orient,h,Bool.false_eq_true,ite_false,ite_true]
  · exact he j
  · exact ⟨(he j).2.1,(he j).1,(add_comm _ _).trans (he j).2.2⟩

theorem orient_correct (k : Fin 4) (E F : Fin 3 → M 3 3) (j : Fin 3) :
    orient k E F j = correctEffect E F j k := by
  fin_cases k <;> fin_cases j <;> rfl

theorem orient_success (k : Fin 4) (ρ : Fin 4 → M 3 3) (E F : Fin 3 → M 3 3) :
    paperSuccess (ρ ∘ relabel k) (orient k E F) (orient k F E) = paperSuccess ρ E F := by
  have link (j : Fin 3) (i : Fin 4) :
      correctEffect (orient k E F) (orient k F E) j i = correctEffect E F j (relabel k i) := by
    fin_cases k <;> fin_cases j <;> fin_cases i <;> rfl
  unfold paperSuccess
  simp_rw [link, Function.comp_apply]
  exact congrArg (fun x : ℝ => x / 12) (Finset.sum_congr rfl fun j _ =>
    Equiv.sum_comp (relabel k) (fun i => (correctEffect E F j i * ρ i).trace.re))

theorem relabel_walsh (k : Fin 4) (ρ : Fin 4 → M 3 3) (j : Fin 3) :
    walsh (ρ ∘ relabel k) j =
      if swapAnswer k j then -walsh ρ j else walsh ρ j := by
  fin_cases k <;> fin_cases j <;> simp [walsh,swapAnswer,relabel] <;> abel

end
end Birrell
