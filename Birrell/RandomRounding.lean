module

public import Birrell.CompressedSpectrum

/-! A probability distribution on all eight rounding choices. -/
/-! Comparison constructions in Appendix B. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

def roundProb (R : Readout) (j : Fin 3) : Fin 2 → ℝ :=
  ![|R.g j|, 1 - |R.g j|]

def zeroFlag : Fin 2 → ℕ := ![0,1]

theorem round_marginal (R : Readout) (j : Fin 3) :
    ∃ H : Fin 2 → M 3 3, (∀ i, Vertex (H i) (zeroFlag i)) ∧
      (∑ i, (↑(roundProb R j i) : ℂ) • H i) = R.F j := by
  obtain ⟨V,hV⟩ := compressed_spectrum R j
  obtain ⟨s,hs,hsg⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |R.g j| * s = -R.g j := by
    rcases le_total 0 (R.g j) with pos|neg
    · exact ⟨-1, Or.inr rfl, by simp [abs_of_nonneg pos]⟩
    · exact ⟨1, Or.inl rfl, by simp [abs_of_nonpos neg]⟩
  let D (x : ℝ) : Fin 3 → ℝ := ![1,-1,x]
  refine ⟨![spectralMat V (D s),spectralMat V (D 0)],?_,?_⟩
  · intro i
    fin_cases i
    · change Vertex (spectralMat V (D s)) 0
      refine Or.inl ⟨rfl,spectral_herm _ _,spectral_refl _ ?_,?_⟩
      · intro i
        fin_cases i <;> first | exact hs | left; rfl | right; rfl
      · rw [spectral_trace]
        rcases hs with rfl|rfl <;> norm_num [D,Fin.sum_univ_succ]
    · change Vertex (spectralMat V (D 0)) 1
      refine Or.inr ⟨rfl,spectral_herm _ _,?_,?_⟩
      · rw [spectral_trace]; norm_num [D,Fin.sum_univ_succ]
      · rw [sqF,Birrell.hs, (spectral_herm V (D 0)).eq, spectral_mul,spectral_trace]
        norm_num [D,Fin.sum_univ_succ]
  · rw [Fin.sum_univ_two,hV]
    change (↑|R.g j| : ℂ) • spectralMat V (D s) +
      (↑(1-|R.g j|) : ℂ) • spectralMat V (D 0) = spectralMat V (D (-R.g j))
    have C (a : ℂ) (d : Fin 3 → ℝ) :
        a • spectralMat V d = (V : M 3 3) * (a • Matrix.diagonal fun i => (d i : ℂ)) *
          (V : M 3 3)ᴴ := by
      rw [spectralMat,← Matrix.smul_mul,← Matrix.mul_smul]
    rw [C,C,← Matrix.add_mul,← Matrix.mul_add,spectralMat]
    congr 2
    have e := congrArg Complex.ofReal hsg
    simp only [Complex.ofReal_mul,Complex.ofReal_neg] at e
    ext a b
    fin_cases a <;> fin_cases b <;> simp [D,e]
    ring

private theorem three_marginal (w : Fin 3 → Fin 2 → ℝ) (hw : ∀ j, ∑ i, w j i = 1)
    (k : Fin 3) (g : Fin 2 → ℝ) :
    (∑ x : Fin 3 → Fin 2, (∏ i, w i (x i)) * g (x k)) = ∑ a, w k a * g a := by
  let f := fun (i : Fin 3) (a : Fin 2) => w i a * if i = k then g a else 1
  have factor (x : Fin 3 → Fin 2) :
      (∏ i, f i (x i)) = (∏ i, w i (x i)) * g (x k) := by
    unfold f
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [← factor]
  rw [← Fintype.prod_sum (κ := fun _ => Fin 2) f, Finset.prod_eq_single k]
  · simp [f]
  · intro i _ hi
    simp [f,hi,hw]
  · simp

def roundWeight (R : Readout) (x : Fin 3 → Fin 2) := ∏ j, roundProb R j (x j)

/-- The mean score is unchanged for every projected tuple. The expected
number of zero entries equals the sum of the three zero probabilities. -/
theorem random_rounding (R : Readout) :
    (∀ x, 0 ≤ roundWeight R x) ∧ (∑ x, roundWeight R x) = 1 ∧
    (∑ x, roundWeight R x * (↑(∑ j, zeroFlag (x j)) : ℝ)) =
      (∑ j, (1 - |R.g j|)) ∧ defect R / 2 ≤ (∑ j, (1 - |R.g j|)) ∧
    ∃ H : (Fin 3 → Fin 2) → Fin 3 → M 3 3, (∀ x j, Vertex (H x j) (zeroFlag (x j))) ∧
      ∀ V, (∑ x, roundWeight R x * projectedScore V (H x)) = projectedScore V R.F := by
  have sum (j) : ∑ i, roundProb R j i = 1 := by simp [roundProb,Fin.sum_univ_two]
  have total : ∑ x, roundWeight R x = 1 := by
    unfold roundWeight
    rw [← Fintype.prod_sum (κ := fun _ => Fin 2) (roundProb R)]
    simp [sum]
  refine ⟨?_,total,?_,?_,?_⟩
  · intro x
    apply Finset.prod_nonneg
    intro j _
    have ha : |R.g j| ≤ 1 := by nlinarith [g_bound R j,sq_abs (R.g j)]
    generalize x j = i
    fin_cases i <;> simp [roundProb,ha]
  · simp_rw [Nat.cast_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (∑ x, roundWeight R x * (↑(zeroFlag (x j)) : ℝ)) = _ from
      three_marginal (roundProb R) sum j (fun i => ↑(zeroFlag i))]
    simp [roundProb,zeroFlag,Fin.sum_univ_two]
  · rw [defect,Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    rw [(block_norms (R.herm j) (R.balance j) (R.refl j)).1]
    nlinarith [sq_abs (R.g j),sq_nonneg (1-|R.g j|)]
  · choose H hver hm using round_marginal R
    refine ⟨fun x j => H j (x j),fun x j => hver j (x j),?_⟩
    intro V
    simp only [projectedScore,mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,total,
      one_mul, ← mul_div_assoc, ← Finset.sum_div]
    congr 2
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    let N := walsh (colOuter V V) j
    have e := three_marginal (roundProb R) sum j (fun i => (H j i * N).trace.re)
    refine e.trans ?_
    rw [← hm j]
    simp only [N,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum,smul_eq_mul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end
end Birrell
