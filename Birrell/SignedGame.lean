module

public import Birrell.BalancedSign
public import Birrell.SignBlocks
public import Birrell.AppendixB

/-! Attainability and reduction for the three binary questions of Paper 2.
The readout depends only on the preparations. The statements about optimality
do not need the adapted block condition or the qutrit bound. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

def optimalScore (U : M 3 4) (b : M 1 4) : ℝ :=
  1/2 + (∑ j, traceNorm (walsh (prep U b) j))/6

theorem simultaneous_signing (U : M 3 4) (b : M 1 4) :
    ∃ R : Readout, ∀ j, BalancedSign (walsh (prep U b) j) (R.obs j) := by
  have step (j : Fin 3) : ∃ W, BalancedSign (walsh (prep U b) j) W := by
    obtain ⟨X,Y,h⟩ := walsh_factor U b j
    exact balanced_sign (by simp [Ix]) X Y h
  choose W hw using step
  obtain ⟨R,e⟩ := pack_reflections W (fun j => (hw j).herm)
    (fun j => (hw j).traceless) (fun j => (hw j).involution)
  refine ⟨R,?_⟩
  rw [e]
  exact hw

variable {U : M 3 4} {b : M 1 4} {O : Fin 3 → Op}

theorem score_optimal {R : Readout}
    (hw : ∀ j, BalancedSign (walsh (prep U b) j) (R.obs j)) :
    score U b R.obs = optimalScore U b := by
  unfold score optimalScore
  rw [Finset.sum_congr rfl (fun j _ => (hw j).optimal)]

theorem score_le_optimalScore (U : M 3 4) (b : M 1 4)
    (ho : ∀ j, BinaryObservable (O j)) : score U b O ≤ optimalScore U b := by
  obtain ⟨R,hw⟩ := simultaneous_signing U b
  rw [← score_optimal hw]
  unfold score
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ => (hw j).dominates (ho j).bounded) (by norm_num))

/-- Equation (B2) with the trace norm itself on the left. The same
readout realises all three identities. -/
theorem optimal_B2 (hn : UnitColumns U b) :
    ∃ R : Readout, score U b R.obs = optimalScore U b ∧
      ∀ j, traceNorm (walsh (prep U b) j) =
        -4 / 3 * R.g j * (walsh (colOuter U U) j).trace.re +
        hs (center (R.F j)) (center (walsh (colOuter U U) j)) +
        2 * hs (R.K j) (walsh (colOuter U b) j) := by
  obtain ⟨R,hw⟩ := simultaneous_signing U b
  refine ⟨R,score_optimal hw,?_⟩
  intro j
  rw [← (hw j).optimal, signed_means hn j]
  exact block_trace (R.herm j) (R.balance j)

/-- A single admissible triple attains the trace-norm expression and
dominates every triple of Hermitian contractions at identical cost. -/
theorem signing_reduction (U : M 3 4) (b : M 1 4) :
    ∃ R : Readout, (∀ j, BalancedSign (walsh (prep U b) j) (R.obs j)) ∧
      (∀ j, BinaryObservable (R.obs j)) ∧ score U b R.obs = optimalScore U b ∧
      ∀ O : Fin 3 → Op, (∀ j, BinaryObservable (O j)) → score U b O ≤ score U b R.obs := by
  obtain ⟨R,hw⟩ := simultaneous_signing U b
  exact ⟨R, hw, fun j => (hw j).observable, score_optimal hw,
    fun _ ho => (score_le_optimalScore U b ho).trans_eq (score_optimal hw).symm⟩

/-- The two shallow lines and the direct slope-13/8 line for arbitrary
Hermitian contractions. -/
theorem observable_shallow (hn : UnitColumns U b) (cross : U * bᴴ = 0)
    (ho : ∀ j, BinaryObservable (O j)) :
    score U b O ≤ 895775/1000000 + 19/20*cost b ∧
    score U b O ≤ 88975/100000 + 9/8*cost b ∧
    score U b O ≤ 88975/100000 + 13/8*cost b := by
  obtain ⟨R,_,_,_,best⟩ := signing_reduction U b
  obtain ⟨a,c,d⟩ := matrix_lines hn cross R
  exact ⟨(best O ho).trans a,(best O ho).trans c,(best O ho).trans d⟩

theorem observable_B1 (h3 : QutritCeiling) (hn : UnitColumns U b) (cross : U * bᴴ = 0)
    (ho : ∀ j, BinaryObservable (O j)) : Lines (score U b O) (cost b) := by
  obtain ⟨R,_,_,_,best⟩ := signing_reduction U b
  obtain ⟨a,c,d⟩ := pure_fit h3 hn cross R
  exact ⟨(best O ho).trans a,(best O ho).trans c,(best O ho).trans d⟩

/-- Produce the existing reduction witness for a finite ensemble. In
particular the original cost is preserved term by term. -/
theorem signing_ensemble {n : ℕ} (w : Fin n → ℝ) (U : Fin n → M 3 4)
    (b : Fin n → M 1 4) (O : Fin n → Fin 3 → Op)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hn : ∀ i, UnitColumns (U i) (b i)) (hc : ∀ i, U i * (b i)ᴴ = 0)
    (ho : ∀ i j, BinaryObservable (O i j)) :
    Reduced (∑ i, w i * score (U i) (b i) (O i)) (∑ i, w i * cost (b i)) := by
  choose R hR using fun i => simultaneous_signing (U i) (b i)
  let a : Fin n → Adapted := fun i => ⟨U i,b i,hn i,hc i,R i⟩
  refine ⟨n,w,a,hw,ht,Finset.sum_le_sum ?_,le_rfl⟩
  intro i _
  exact mul_le_mul_of_nonneg_left ((score_le_optimalScore _ _ (ho i)).trans_eq
    (score_optimal (hR i)).symm) (hw i)

end
end Birrell
