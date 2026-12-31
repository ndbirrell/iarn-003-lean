module

public import Birrell.EqualityEffects
public import Birrell.EqualityOrbit

/-! Intrinsic and explicit unitary classifications. The input relabelling
is a translation of the two bits. A question's output labels are exchanged
exactly when the distinguished letter has a negative answer. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

variable {ρ : Fin 4 → M 3 3} {E F : Fin 3 → M 3 3}

/-- The canonical form uses one and the same unitary for all four
preparations. There are only four possible choices of the axis label. -/
def StandardLetters (ρ : Fin 4 → M 3 3) (k : Fin 4) : Prop :=
  ∃ W : unitary (M 3 3),
    ρ k = (W : M 3 3) * trineAxis * (W : M 3 3)ᴴ ∧
    ∀ j : Fin 3, ρ (relabel k j.succ) = (W : M 3 3) * trineState j * (W : M 3 3)ᴴ

theorem RayProjector.conjugate {A : M 3 3} (h : RayProjector A) (W : unitary (M 3 3)) :
    RayProjector ((W : M 3 3) * A * (W : M 3 3)ᴴ) := by
  obtain ⟨v,hv,rfl⟩ := h
  have l : (W : M 3 3)ᴴ * (W : M 3 3) = 1 := W.property.1
  refine ⟨(W : M 3 3) * v,?_,?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (W : M 3 3)ᴴ,
      l, Matrix.one_mul, hv]
  · rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]

theorem standard_letters_iff (ρ : Fin 4 → M 3 3) (k : Fin 4) :
    StandardLetters ρ k ↔ TrineLetters (ρ ∘ relabel k) := by
  constructor
  · rintro ⟨W,base,pairs⟩
    have u : (W : M 3 3) * (W : M 3 3)ᴴ = 1 := W.property.2
    unfold TrineLetters
    simp only [Function.comp_apply, relabel_zero,base,pairs]
    refine ⟨standard_trine.axis.conjugate W, fun j => (standard_trine.rays j).conjugate W,?_⟩
    have e := congrArg (fun B : M 3 3 => (W : M 3 3) * B * (W : M 3 3)ᴴ)
      standard_trine.total
    simpa only [frameSum,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,u] using e
  · intro h
    unfold TrineLetters at h
    obtain ⟨W,base,pairs⟩ := frame_unitary standard_trine h
    exact ⟨W,by simpa only [Function.comp_apply,relabel_zero] using base.symm,
      fun j => (pairs j).symm⟩

/-- Intrinsic equality test, expressed in the original effect labels. -/
theorem trine_success_iff {k : Fin 4} (g : TrineLetters (ρ ∘ relabel k))
    (hρ : ∀ i, Density (ρ i)) (he : ∀ j, BinaryEffects (E j) (F j)) :
    paperSuccess ρ E F = 7/8 ↔
      ∀ j : Fin 3, correctEffect E F j k = ρ k + ρ (relabel k j.succ) := by
  rw [← orient_success k, g.success_iff (fun i => hρ (relabel k i)) (orient_effects k he)]
  simp only [orient_correct, Function.comp_apply, relabel_zero]

/-- The binary effects are forced by the preparation tuple alone. -/
theorem unique_binary_effects {G H : Fin 3 → M 3 3}
    (hρ : ∀ i, Density (ρ i)) (he : ∀ j, BinaryEffects (E j) (F j))
    (eq : paperSuccess ρ E F = 7/8) (hg : ∀ j, BinaryEffects (G j) (H j))
    (eq' : paperSuccess ρ G H = 7/8) : E = G ∧ F = H := by
  obtain ⟨k,g⟩ := equality_states hρ he eq
  have a : orient k E F = orient k G H := by
    funext j
    rw [orient_correct, orient_correct, (trine_success_iff g hρ he).mp eq j,
      (trine_success_iff g hρ hg).mp eq' j]
  have b : orient k F E = orient k H G := by
    funext j
    apply add_left_cancel (a := orient k E F j)
    rw [(orient_effects k he j).2.2, a, (orient_effects k hg j).2.2]
  exact ⟨by rw [← orient_involution k E F, a, b, orient_involution],
    by rw [← orient_involution k F E, b, a, orient_involution]⟩

/-- An explicit representative for the joint orbit of the preparations
and measurements. E is the effect for the positive output before the
relabeling, F for the negative output. -/
def StandardStrategy (ρ : Fin 4 → M 3 3) (E F : Fin 3 → M 3 3) : Prop :=
  ∃ (k : Fin 4) (W : unitary (M 3 3)),
    ρ k = (W : M 3 3) * trineAxis * (W : M 3 3)ᴴ ∧
    (∀ j : Fin 3, ρ (relabel k j.succ) = (W : M 3 3) * trineState j * (W : M 3 3)ᴴ) ∧
    (∀ j : Fin 3, orient k E F j = (W : M 3 3) * (1 - trineRay j) * (W : M 3 3)ᴴ) ∧
    (∀ j : Fin 3, orient k F E j = (W : M 3 3) * trineRay j * (W : M 3 3)ᴴ)

theorem standard_strategy_iff (he : ∀ j, BinaryEffects (E j) (F j)) :
    StandardStrategy ρ E F ↔ ∃ k : Fin 4, StandardLetters ρ k ∧
      ∀ j : Fin 3, correctEffect E F j k = ρ k + ρ (relabel k j.succ) := by
  have link (W : unitary (M 3 3)) (j : Fin 3) :
      (W : M 3 3) * (1 - trineRay j) * (W : M 3 3)ᴴ =
      (W : M 3 3) * trineAxis * (W : M 3 3)ᴴ +
      (W : M 3 3) * trineState j * (W : M 3 3)ᴴ := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, trineState]
    congr 2
    abel
  constructor
  · rintro ⟨k,W,q,r,a,_⟩
    refine ⟨k,⟨W,q,r⟩,?_⟩
    intro j
    rw [← orient_correct,a,link,q,r]
  · rintro ⟨k,⟨W,q,r⟩,h⟩
    have a (j : Fin 3) : orient k E F j =
        (W : M 3 3) * (1 - trineRay j) * (W : M 3 3)ᴴ := by
      rw [orient_correct,h,q,r,link]
    refine ⟨k,W,q,r,a,?_⟩
    intro j
    have u : (W : M 3 3) * (W : M 3 3)ᴴ = 1 := W.property.2
    have s := (orient_effects k he j).2.2
    rw [a, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, u] at s
    exact add_left_cancel (s.trans (sub_add_cancel _ _).symm)

/-- Theorem 3, equality and converse for the original qutrit game. -/
theorem theorem3_equality (hρ : ∀ i, Density (ρ i)) (he : ∀ j, BinaryEffects (E j) (F j)) :
    paperSuccess ρ E F = 7/8 ↔ StandardStrategy ρ E F := by
  rw [standard_strategy_iff he]
  constructor
  · intro eq
    obtain ⟨k,g⟩ := equality_states hρ he eq
    exact ⟨k,(standard_letters_iff ρ k).mpr g, (trine_success_iff g hρ he).mp eq⟩
  · rintro ⟨k,g,h⟩
    exact (trine_success_iff ((standard_letters_iff ρ k).mp g) hρ he).mpr h

end
end Birrell
