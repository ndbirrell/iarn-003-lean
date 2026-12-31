module

public import Birrell.BinaryGame

/-! Measurement compression for a supplied four-coordinate representation.
The hypotheses permit zero padding. Finding coordinates that fit a given
leakage budget is a separate problem. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem BinaryObservable.compress {A : Matrix ι ι ℂ} (ha : BinaryObservable A)
    {T : Matrix ι κ ℂ} (ht : ‖T‖ ≤ 1) :
    BinaryObservable (Tᴴ * A * T) := by
  refine ⟨Matrix.isHermitian_conjTranspose_mul_mul _ ha.1, ?_⟩
  have e : ‖Tᴴ * A‖ ≤ 1 := by
    calc
      _ ≤ ‖Tᴴ‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right
        ((Matrix.l2_opNorm_conjTranspose T).le.trans ht) (norm_nonneg _)
      _ ≤ 1 := by rw [one_mul]; exact ha.2
  calc
    _ ≤ ‖Tᴴ * A‖ * ‖T‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right e (norm_nonneg _)
    _ ≤ 1 := by rw [one_mul]; exact ht

omit [DecidableEq ι] [DecidableEq κ] in
theorem compression_pairing (A : Matrix ι ι ℂ) (T : Matrix ι κ ℂ)
    (B : Matrix κ κ ℂ) :
    (A * (T * B * Tᴴ)).trace = (Tᴴ * A * T * B).trace := by
  rw [← Matrix.mul_assoc A _ Tᴴ, trace_mul_comm]
  simp only [Matrix.mul_assoc]

variable {U : M 3 4} {b : M 1 4} {T : Matrix ι Ix ℂ}

/-- The image of the four weighted preparations under a coordinate map. -/
def imagePrep (T : Matrix ι Ix ℂ) (U : M 3 4) (b : M 1 4) (i : Fin 4) :=
  T * prep U b i * Tᴴ

omit [DecidableEq ι] in
/-- One only needs isometry on the four preparation columns. -/
theorem imagePrep_trace (hn : UnitColumns U b)
    (hs : ∀ i, Tᴴ * T * ket U b i = ket U b i) (i : Fin 4) :
    (imagePrep T U b i).trace = 1/4 := by
  rw [imagePrep, trace_mul_comm, ← Matrix.mul_assoc, prep, ← Matrix.mul_assoc, hs i]
  exact prep_trace hn i

theorem compression_score (hn : UnitColumns U b)
    (hs : ∀ i, Tᴴ * T * ket U b i = ket U b i)
    {E F : Fin 3 → Matrix ι ι ℂ} (he : ∀ j, BinaryEffects (E j) (F j)) :
    bornScore (imagePrep T U b) E F =
      score U b (fun j => Tᴴ * (E j - F j) * T) := by
  have e (j : Fin 3) : walsh (imagePrep T U b) j = T * walsh (prep U b) j * Tᴴ := by
    fin_cases j <;> simp [imagePrep, walsh, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul,
      Matrix.sub_mul]
  rw [born_formula (imagePrep_trace hn hs) (fun j => (he j).2.2)]
  unfold score
  simp_rw [e, compression_pairing]

/-- The same four-dimensional readout dominates every binary POVM on
the ambient space. Neither a full-rank tuple nor a global isometry is needed. -/
theorem compressed_signing (hn : UnitColumns U b)
    (ht : ‖T‖ ≤ 1) (hs : ∀ i, Tᴴ * T * ket U b i = ket U b i) :
    ∃ R : Readout, (∀ j, BalancedSign (walsh (prep U b) j) (R.obs j)) ∧
      score U b R.obs = optimalScore U b ∧
      ∀ E F : Fin 3 → Matrix ι ι ℂ, (∀ j, BinaryEffects (E j) (F j)) →
        bornScore (imagePrep T U b) E F ≤ score U b R.obs := by
  obtain ⟨R,hw,_,eq,best⟩ := signing_reduction U b
  refine ⟨R,hw,eq,?_⟩
  intro E F he
  rw [compression_score hn hs he]
  exact best _ fun j => (he j).observable.compress ht

/-- Interface to the remaining geometric reduction. Supply a representation
for each seed and a comparison of mean costs. The measurements need no
additional reduction hypothesis. -/
theorem compressed_ensemble {n : ℕ} {q : ℝ}
    (w : Fin n → ℝ) (U : Fin n → M 3 4) (b : Fin n → M 1 4)
    (T : Fin n → Matrix ι Ix ℂ) (E F : Fin n → Fin 3 → Matrix ι ι ℂ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hn : ∀ i, UnitColumns (U i) (b i)) (hc : ∀ i, U i * (b i)ᴴ = 0)
    (hs : ∀ i, ‖T i‖ ≤ 1)
    (hk : ∀ i k, (T i)ᴴ * T i * ket (U i) (b i) k = ket (U i) (b i) k)
    (he : ∀ i j, BinaryEffects (E i j) (F i j))
    (hq : (∑ i, w i * cost (b i)) ≤ q) :
    Reduced (∑ i, w i * bornScore (imagePrep (T i) (U i) (b i)) (E i) (F i)) q := by
  simp_rw [fun i => compression_score (hn i) (hk i) (he i)]
  obtain ⟨m,v,a,hv,h1,hp,hb⟩ := signing_ensemble w U b
    (fun i j => (T i)ᴴ * (E i j - F i j) * T i) hw ht hn hc
    (fun i j => (he i j).observable.compress (hs i))
  exact ⟨m,v,a,hv,h1,hp,hb.trans hq⟩

end
end Birrell
