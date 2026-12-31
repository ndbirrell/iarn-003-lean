module

public import Birrell.FitGeometry

/-! Geometric dimension reduction of the pure four-letter game.
Both the coordinate choice and the optimal readout are independent of
the comparison projector and the original measurements. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The geometric step of Lemma 4. In particular the two hypotheses on
the map in compressed_signing are now conclusions. -/
theorem geometric_reduction {A : Matrix ι (Fin 4) ℂ} (ha : WeightedFour A) :
    ∃ (U : M 3 4) (b : M 1 4) (T : Matrix ι Ix ℂ),
      UnitColumns U b ∧ U * bᴴ = 0 ∧ ‖T‖ ≤ 1 ∧
      (∀ i, Tᴴ * T * ket U b i = ket U b i) ∧
      imagePrep T U b = pureLetters A ∧
      (∀ P : Matrix ι ι ℂ, IsStarProjection P → P.rank ≤ 3 →
        cost b ≤ projectorCost P (A * Aᴴ)) ∧
      (3 ≤ Fintype.card ι → ∃ P : Matrix ι ι ℂ,
        IsStarProjection P ∧ P.rank = 3 ∧ projectorCost P (A * Aᴴ) = cost b) := by
  obtain ⟨f⟩ := four_fit A
  refine ⟨f.U,f.b,f.T,f.columns ha,f.cross,f.bound,f.iso_ket,f.image_eq,
    fun _ hp hr => f.cost_le ha hp hr,?_⟩
  intro dim
  obtain ⟨P,hp,hr,e,_⟩ := f.ambient_minimum ha dim
  exact ⟨P,hp,hr,e⟩

/-- A single adapted strategy dominates every ambient POVM triple and
has cost no greater than for any projector of rank at most three. -/
theorem pure_adapted {A : Matrix ι (Fin 4) ℂ} (ha : WeightedFour A) :
    ∃ a : Adapted, a.p = optimalScore a.U a.b ∧
      (∀ E F : Fin 3 → Matrix ι ι ℂ, (∀ j, BinaryEffects (E j) (F j)) →
        bornScore (pureLetters A) E F ≤ a.p) ∧
      ∀ P : Matrix ι ι ℂ, IsStarProjection P → P.rank ≤ 3 →
        a.q ≤ projectorCost P (A * Aᴴ) := by
  obtain ⟨U,b,T,hn,hc,ht,hk,he,hq,_⟩ := geometric_reduction ha
  obtain ⟨R,_,eq,dom⟩ := compressed_signing hn ht hk
  rw [he] at dom
  exact ⟨⟨U,b,hn,hc,R⟩,eq,dom,hq⟩

/-- Shared randomness may change the original projector and measurements
at every seed. The output is precisely the witness used by Appendix B. -/
theorem pure_ensemble {n : ℕ} (w : Fin n → ℝ)
    (A : Fin n → Matrix ι (Fin 4) ℂ) (P : Fin n → Matrix ι ι ℂ)
    (E F : Fin n → Fin 3 → Matrix ι ι ℂ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (ha : ∀ i, WeightedFour (A i)) (hp : ∀ i, IsStarProjection (P i))
    (hr : ∀ i, (P i).rank ≤ 3) (he : ∀ i j, BinaryEffects (E i j) (F i j)) :
    Reduced (∑ i, w i * bornScore (pureLetters (A i)) (E i) (F i))
      (∑ i, w i * projectorCost (P i) (A i * (A i)ᴴ)) := by
  choose a h using fun i => pure_adapted (ha i)
  exact ⟨n,w,a,hw,ht,
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((h i).2.1 _ _ (he i)) (hw i),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((h i).2.2 _ (hp i) (hr i)) (hw i)⟩

variable {A : Matrix ι (Fin 4) ℂ} {P : Matrix ι ι ℂ} {E F : Fin 3 → Matrix ι ι ℂ}

theorem pure_reduced (ha : WeightedFour A) (hp : IsStarProjection P) (hr : P.rank ≤ 3)
    (he : ∀ j, BinaryEffects (E j) (F j)) :
    Reduced (bornScore (pureLetters A) E F) (projectorCost P (A * Aᴴ)) := by
  obtain ⟨a,_,best,cmp⟩ := pure_adapted ha
  refine ⟨1,fun _ => 1,fun _ => a,fun _ => zero_le_one,by simp,?_,?_⟩
  · simpa using best E F he
  · simpa using cmp P hp hr

/-- Unconditional bounds for pure states in any finite dimension. -/
theorem pure_shallow (ha : WeightedFour A) (hp : IsStarProjection P) (hr : P.rank ≤ 3)
    (he : ∀ j, BinaryEffects (E j) (F j)) :
    let p := bornScore (pureLetters A) E F
    let q := projectorCost P (A * Aᴴ)
    p ≤ 895775/1000000 + 19/20*q ∧ p ≤ 88975/100000 + 9/8*q ∧
      p ≤ 88975/100000 + 13/8*q :=
  reduced_shallow (pure_reduced ha hp hr he)

theorem pure_B1 (h3 : QutritCeiling) (ha : WeightedFour A) (hp : IsStarProjection P)
    (hr : P.rank ≤ 3) (he : ∀ j, BinaryEffects (E j) (F j)) :
    Lines (bornScore (pureLetters A) E F) (projectorCost P (A * Aᴴ)) :=
  reduced_B1 h3 (pure_reduced ha hp hr he)

end
end Birrell
