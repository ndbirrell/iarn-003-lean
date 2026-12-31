module

public import Birrell.EqualityClassification
public import Birrell.EqualityAxis
public import Birrell.EqualityInvertible

/-! The conclusions of Theorem 3 in the original letter and effect labels.
The unitary witness need not be unique. The distinguished letter and
the binary POVMs are unique. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

variable {ρ : Fin 4 → M 3 3} {E F : Fin 3 → M 3 3}

/-- Success for a fixed letter, averaged over the three questions. -/
def letterSuccess (ρ : Fin 4 → M 3 3) (E F : Fin 3 → M 3 3) (i : Fin 4) : ℝ :=
  (∑ j, (correctEffect E F j i * ρ i).trace.re) / 3

private theorem letter_success_canonical (g : TrineLetters ρ)
    (he : ∀ j, BinaryEffects (E j) (F j))
    (a : ∀ j : Fin 3, E j = ρ 0 + ρ j.succ) :
    letterSuccess ρ E F 0 = 1 ∧
      ∀ l : Fin 3, letterSuccess ρ E F l.succ = 5/6 := by
  unfold TrineLetters at g
  have first (j : Fin 3) : (E j * ρ 0).trace = 1 := by
    rw [a, Matrix.add_mul, g.axis.square, g.orthogonal' j, add_zero, g.axis.tr]
  have paired (j : Fin 3) : (E j * ρ j.succ).trace = 1 := by
    rw [a, Matrix.add_mul, g.orthogonal j, zero_add, (g.rays j).square, (g.rays j).tr]
  have miss (j l : Fin 3) (h : j ≠ l) : (F j * ρ l.succ).trace = 3/4 := by
    have e : F j = 1 - E j := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (he j).2.2)
    rw [e,a, Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul,g.orthogonal l,zero_add,
      trace_sub,(g.rays l).tr,g.overlap h]
    norm_num
  constructor
  · norm_num [letterSuccess, Fin.sum_univ_three,correctEffect,first]
  · intro l
    fin_cases l <;> norm_num [letterSuccess,Fin.sum_univ_three,correctEffect,
      show (E 0 * ρ 1).trace = 1 from paired 0,
      show (F 0 * ρ 2).trace = 3/4 from miss 0 1 (by decide),
      show (F 0 * ρ 3).trace = 3/4 from miss 0 2 (by decide),
      show (F 1 * ρ 1).trace = 3/4 from miss 1 0 (by decide),
      show (E 1 * ρ 2).trace = 1 from paired 1,
      show (F 1 * ρ 3).trace = 3/4 from miss 1 2 (by decide),
      show (F 2 * ρ 1).trace = 3/4 from miss 2 0 (by decide),
      show (F 2 * ρ 2).trace = 3/4 from miss 2 1 (by decide),
      show (E 2 * ρ 3).trace = 1 from paired 2]

theorem optimum_letter_success {k : Fin 4} (g : TrineLetters (ρ ∘ relabel k))
    (hρ : ∀ i, Density (ρ i)) (he : ∀ j, BinaryEffects (E j) (F j))
    (eq : paperSuccess ρ E F = 7/8) :
    letterSuccess ρ E F k = 1 ∧ ∀ i, i ≠ k → letterSuccess ρ E F i = 5/6 := by
  have a := (trine_success_iff g hρ he).mp eq
  have h := letter_success_canonical g (orient_effects k he) (by
    intro j
    rw [orient_correct, a]
    simp [relabel_zero])
  have link (j : Fin 3) (i : Fin 4) :
      correctEffect (orient k E F) (orient k F E) j i = correctEffect E F j (relabel k i) := by
    fin_cases k <;> fin_cases j <;> fin_cases i <;> rfl
  have e (i : Fin 4) : letterSuccess (ρ ∘ relabel k) (orient k E F) (orient k F E) i =
      letterSuccess ρ E F (relabel k i) := by simp only [letterSuccess,link,Function.comp_apply]
  simp_rw [e] at h
  refine ⟨by simpa only [relabel_zero] using h.1,?_⟩
  intro i hi
  obtain ⟨u,rfl⟩ := (relabel k).surjective i
  cases u using Fin.cases with
  | zero => exact (hi (relabel_zero k)).elim
  | succ j => exact h.2 j

/-- The unique axis and the paired effects in the manuscript's description.
The other three rank-one density matrices are planar with overlap 1/4. -/
theorem theorem3_rigidity (hρ : ∀ i, Density (ρ i)) (he : ∀ j, BinaryEffects (E j) (F j))
    (eq : paperSuccess ρ E F = 7/8) :
    (∀ i, RayProjector (ρ i)) ∧ (∃! k, AxisLetter ρ k) ∧
    (∀ j, IsUnit (walsh (withPrior ρ) j)) ∧
    (∃ k : Fin 4, AxisLetter ρ k ∧
      (∀ i l : Fin 3, i ≠ l →
        (ρ (relabel k i.succ) * ρ (relabel k l.succ)).trace = 1/4) ∧
      (∀ j : Fin 3, correctEffect E F j k = ρ k + ρ (relabel k j.succ)) ∧
      letterSuccess ρ E F k = 1 ∧ ∀ i, i ≠ k → letterSuccess ρ E F i = 5/6) ∧
    (∀ G H : Fin 3 → M 3 3, (∀ j, BinaryEffects (G j) (H j)) →
      paperSuccess ρ G H = 7/8 → E = G ∧ F = H) := by
  obtain ⟨k,g⟩ := equality_states hρ he eq
  have axis := trine_axis_iff g
  have ov : TrineFrame ((ρ ∘ relabel k) 0)
      (fun j : Fin 3 => (ρ ∘ relabel k) j.succ) := g
  exact ⟨trine_pure g, ⟨k,(axis k).mpr rfl, fun i hi => (axis i).mp hi⟩,
    signed_mean_unit g,
    ⟨k,(axis k).mpr rfl,fun _ _ h => ov.overlap h,
      (trine_success_iff g hρ he).mp eq, optimum_letter_success g hρ he eq⟩,
    fun _ _ hg e => unique_binary_effects hρ he eq hg e⟩

end
end Birrell
