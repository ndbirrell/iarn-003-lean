module

public import Birrell.LemmaFour
public import Birrell.QutritExample

/-! The exact qutrit optimum, combining the upper bound and a rational
witness. This root also exports the consequences for Lemma 4. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell

/-- No exclusion constraint is needed for the upper bound. The witness
in qutrit_attainment also achieves zero loss with two exclusion labels. -/
theorem theorem3_maximum :
    IsGreatest {p : ℝ | ∃ (ρ : Fin 4 → M 3 3) (E F : Fin 3 → M 3 3),
      (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧
        paperSuccess ρ E F = p} (7/8) := by
  constructor
  · obtain ⟨ρ,E,F,_,hρ,he,hp,_⟩ := qutrit_attainment
    exact ⟨ρ,E,F,hρ,he,hp⟩
  · rintro _ ⟨ρ,E,F,hρ,he,rfl⟩
    exact theorem3_upper (fun i => (hρ i).1) (fun i => (hρ i).2)
      (fun j => (he j).1) (fun j => (he j).2.1) (fun j => (he j).2.2)

end Birrell
