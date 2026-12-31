module

public import Birrell.DecodeSign
public import Birrell.DecodeMetric

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

def densityEnergy (t z : Fin 4 → ℝ) := ∑ k, ∑ l, metric t k l * (z k * z l)

theorem energy_sum (A : M 4 4) (s t : Fin 4 → ℝ)
    (he : A*Aᴴ = Matrix.diagonal fun k => (s k : ℂ)) :
    (∑ j, energy t (walsh (colOuter A A) j)) =
      4 * (∑ i, densityEnergy t (fun k => Complex.normSq (A k i))) -
      ∑ k, s k ^ 2 / t k := by
  have e (k l) : ∑ j, Complex.normSq (walsh (colOuter A A) j k l) =
      4 * (∑ i, Complex.normSq (A k i) * Complex.normSq (A l i)) -
      Complex.normSq ((A*Aᴴ) k l) := by
    let Z (i) : M 1 1 := of fun _ _ => colOuter A A i k l
    have eq (j) : sqF (walsh Z j) = Complex.normSq (walsh (colOuter A A) j k l) := by
      fin_cases j <;> simp [Z,walsh,sqF_entries]
    have h := walsh_parseval Z
    simp_rw [eq] at h
    simpa [sqF_entries,Z,Matrix.sum_apply,colOuter,Matrix.mul_apply,Complex.star_def,
      Complex.normSq_conj,map_mul] using h
  have d (k) : ∑ l, metric t k l * Complex.normSq ((A*Aᴴ) k l) = s k^2 / t k := by
    rw [he,Finset.sum_eq_single k]
    · simp [metric,Complex.normSq_ofReal]; ring
    · intro l _ h; simp [h.symm]
    · simp
  unfold energy densityEnergy
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i k => ∑ l, metric t k l *
    (Complex.normSq (A k i)*Complex.normSq (A l i))),Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i l => metric t k l *
    (Complex.normSq (A k i)*Complex.normSq (A l i))),← d,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.mul_sum,e,← Finset.mul_sum]; ring

theorem energy_all (A : M 4 4) (s t : Fin 4 → ℝ)
    (he : A*Aᴴ = Matrix.diagonal fun k => (s k : ℂ))
    (hn : ∀ i, 0 ≤ t i) (ht : ∑ i, t i = 1) (z : Fin 3 → ℝ)
    (hz : ∀ j k l, t k + t l = 0 →
      (walsh (colOuter A A) j - (z j : ℂ) • (1 : M 4 4)) k l = 0) :
    (∑ j, (bias A j)^2) ≤
      4 * (∑ i, densityEnergy t (fun k => Complex.normSq (A k i))) -
      (∑ k, s k ^ 2 / t k) + ∑ j, shiftCost t (walsh (colOuter A A) j) (z j) := by
  rw [← energy_sum A s t he,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨U,hu⟩ := column_sign A j
  have b := energy_bound hu.herm hu.involution hn ht (hz j)
  rw [shift_energy, Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_smul,
    hu.traceless,smul_zero,sub_zero,hu.optimal] at b
  exact b

theorem zero_entry (A : M 4 4) (s t : Fin 4 → ℝ)
    (he : A*Aᴴ = Matrix.diagonal fun k => (s k : ℂ))
    (hn : ∀ i, 0 ≤ t i) (h : ∀ i, t i = 0 → s i = 0) (j k l)
    (hz : t k + t l = 0) :
    (walsh (colOuter A A) j - ((0:ℝ) : ℂ) • (1 : M 4 4)) k l = 0 := by
  have eq : ∑ i, Complex.normSq (A k i) = 0 := by
    have g := congrArg (fun X : M 4 4 => X k k) he
    simpa [Matrix.mul_apply,Complex.star_def,Complex.mul_conj,← Complex.ofReal_sum,
      h k (by linarith [hn k,hn l])] using g
  have ha (i) : A k i = 0 := Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (A k i))).mp eq i
      (Finset.mem_univ _))
  fin_cases j <;> simp [walsh,colOuter,ha]

end
end Birrell.Decode
