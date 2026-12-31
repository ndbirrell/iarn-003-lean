module

public import Birrell

/-! The scalar sign choice for Paper 2, Lemma 4. -/
@[expose] public section

set_option autoImplicit false
namespace Birrell

/-- Extend the positive indices to a pair using only zero entries.
The other pair receives the negative sign, including any remaining zeros. -/
theorem sign_choice {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (four : Fintype.card ι = 4)
    (pos : (Finset.univ.filter fun i => 0 < d i).card ≤ 2)
    (neg : (Finset.univ.filter fun i => d i < 0).card ≤ 2) :
    ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ (∑ i, s i) = 0 ∧
      (∀ i, s i * d i = |d i|) ∧ (Finset.univ.filter fun i => s i = 1).card = 2 ∧
      (Finset.univ.filter fun i => s i = -1).card = 2 := by
  have room : 2 ≤ (Finset.univ.filter fun i => ¬ d i < 0).card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => d i < 0)
    rw [Finset.card_univ, four] at h
    omega
  have sub : (Finset.univ.filter fun i => 0 < d i) ⊆
      (Finset.univ.filter fun i => ¬ d i < 0) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.not_gt⟩
  obtain ⟨p, hp, hn, pair⟩ := Finset.exists_subsuperset_card_eq sub pos room
  have inside : (Finset.univ.filter fun i => i ∈ p) = p := by ext; simp
  have outside : (Finset.univ.filter fun i => i ∉ p).card = 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => i ∈ p)
    rw [inside, pair, Finset.card_univ, four] at h
    omega
  let s : ι → ℝ := fun i => if i ∈ p then 1 else -1
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ p <;> simp [s, hi]
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ p)]
    have plus : (∑ i ∈ p, s i) = ∑ _i ∈ p, (1 : ℝ) :=
      Finset.sum_congr rfl fun i hi => ite_eq_left hi
    have minus : (∑ i ∈ Finset.univ.filter (fun i => i ∉ p), s i) =
        ∑ _i ∈ Finset.univ.filter (fun i => i ∉ p), (-1 : ℝ) :=
      Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2
    rw [inside, plus, minus]
    norm_num [pair, outside]
  · intro i
    by_cases hi : i ∈ p
    · have hd := le_of_not_gt (Finset.mem_filter.mp (hn hi)).2
      simp [s, hi, abs_of_nonneg hd]
    · have hd : d i ≤ 0 := le_of_not_gt fun h => hi (hp (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h⟩))
      simp [s, hi, abs_of_nonpos hd]
  · have e : (Finset.univ.filter fun i => s i = 1) = p := by
      ext i
      by_cases hi : i ∈ p <;> norm_num [s, hi]
    rw [e, pair]
  · have e : (Finset.univ.filter fun i => s i = -1) =
        Finset.univ.filter (fun i => i ∉ p) := by
      ext i
      by_cases hi : i ∈ p <;> norm_num [s, hi]
    rw [e, outside]

end Birrell
