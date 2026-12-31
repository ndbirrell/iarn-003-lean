module

public import Birrell.LatProject

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}
local notation "Mat" => M d d
variable {ρ σ : Fin 4 → M d d} {P : M d d} {t : Fin 4 → ℝ} {q : ℝ}

variable {E F : Fin 3 → M d d} {D : Fin 4 → M d d}

/-- Swap the omitted label to zero. The questions are permuted and
two of the binary answers may have to be interchanged. -/
theorem relabel (he : ∀ j, BinaryEffects (E j) (F j)) (s : Fin 4) :
    ∃ E' F' : Fin 3 → Mat, (∀ j, BinaryEffects (E' j) (F' j)) ∧
      paperSuccess (ρ ∘ Equiv.swap 0 s) E' F' = paperSuccess ρ E F := by
  have r (i) : BinaryEffects (F i) (E i) := ⟨(he i).2.1,(he i).1,by rw [add_comm,(he i).2.2]⟩
  fin_cases s
  · exact ⟨E,F,he,by simp⟩
  · refine ⟨![E 0,F 2,F 1],![F 0,E 2,E 1],?_,?_⟩
    · intro j;fin_cases j;exact he _;exact r _;exact r _
    norm_num [paperSuccess,correctEffect,Fin.sum_univ_three,Fin.sum_univ_four,Equiv.swap_apply_def]
    ring
  · refine ⟨![F 2,E 1,F 0],![E 2,F 1,E 0],?_,?_⟩
    · intro j;fin_cases j;exact r _;exact he _;exact r _
    norm_num [paperSuccess,correctEffect,Fin.sum_univ_three,Fin.sum_univ_four,Equiv.swap_apply_def]
    ring
  · refine ⟨![F 1,F 0,E 2],![E 1,E 0,F 2],?_,?_⟩
    · intro j;fin_cases j;exact r _;exact r _;exact he _
    norm_num [paperSuccess,correctEffect,Fin.sum_univ_three,Fin.sum_univ_four,Equiv.swap_apply_def]
    ring

theorem swap_data (h : ∀ i, Ray (ρ i)) (he : ∀ j, BinaryEffects (E j) (F j))
    (l : NullExclusion D) (P : Mat) :
    ∃ (ρ' : Fin 4 → Mat) (E' F' : Fin 3 → Mat) (D' : Fin 4 → Mat),
    (∀ i, Ray (ρ' i)) ∧ (∀ j, BinaryEffects (E' j) (F' j)) ∧ NullExclusion D' ∧
    D' 0 = 0 ∧ paperSuccess ρ' E' F' = paperSuccess ρ E F ∧ paperCost P ρ' = paperCost P ρ ∧
    matchLoss ρ' D' = matchLoss ρ D := by
  obtain ⟨s,hs⟩ := l.2.2
  obtain ⟨A,B,obs,e⟩ := relabel (ρ:=ρ) he s
  let p := Equiv.swap 0 s
  have z : (D ∘ p) 0=0 := by simp [p,hs]
  refine ⟨ρ ∘ p,A,B,D ∘ p,fun i => h _,obs,⟨fun i => l.1 _,?_,⟨0,z⟩⟩,z,e,?_,?_⟩
  · exact (Equiv.sum_comp p D).trans l.2.1
  · simp only [paperCost,Function.comp_apply,Equiv.sum_comp]
  · exact Equiv.sum_comp p (fun i => (D i * ρ i).trace.re)

end
end Birrell.Lat
