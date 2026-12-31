module

public import Birrell.ComparisonFit
public import Birrell.ComparisonLift
public import Birrell.TripleExclusion
public import Birrell.EqualFamily
public import Birrell.IsolatedFamily

/-! Comparison constructions in Appendix B. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- Combine independently certified Gram, mean, and bias data. -/
theorem family_witness (hc : 4 ≤ Fintype.card ι) {A : M 4 4}
    {d : Fin 4 → ℝ} {v b : ℝ} (lo : -(1/2) ≤ v) (hi : v ≤ 0)
    (hn : ∀ i, (Aᴴ * A) i i = 1/4)
    (ho : ∀ i l : Fin 3, i ≠ l → (Aᴴ * A) i.succ l.succ = (v : ℂ)/4)
    (hd : A * Aᴴ = Matrix.diagonal (fun i => (d i : ℂ)))
    (hz : 0 ≤ d 0) (hm : ∀ i, d 0 ≤ d i) (hs : ∑ i, d i = 1)
    (hb : ∀ j, (walsh (colOuter A A) j).IsHermitian ∧
        traceNorm (walsh (colOuter A A) j) = b) :
    ComparisonWitness ι (d 0) (1/2 + 3*b/6) := by
  obtain ⟨J,hj⟩ := embed_four hc
  obtain ⟨D,hD,sumD,zeroD⟩ := triple_exclusion lo hi hn ho
  obtain ⟨C,hc',hc0⟩ := pad_exclusion (ρ := letters4 A) hj hD sumD (by
    intro j
    rw [letters4,Matrix.mul_smul,trace_smul,zeroD j,smul_zero])
  refine ⟨padded J ∘ letters4 A,C,fun i => pad_pure hj (letters4_pure hn i),
    diagonal_fit hc hj hz hm hs ?_,pad_decoder hj (letters4_decoder hn hb),hc',hc0⟩
  simp only [meanState,Function.comp_apply,padded,letters4,← Matrix.sum_mul,
    ← Matrix.mul_sum,← Finset.smul_sum,sum_colOuter,hd,Matrix.mul_smul,
    Matrix.smul_mul,smul_smul]
  norm_num

/-- The four equal overlaps, including q=0 and q=1/4. -/
theorem B7_attainment (hc : 4 ≤ Fintype.card ι) {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    ComparisonWitness ι q (equalOverlap q) := by
  let r := (1-q)/3
  have hr : 0 ≤ r := by unfold r; linarith
  have hqr : q ≤ r := by unfold r; linarith
  obtain ⟨A,hg,hd,hb⟩ := B7_family lo hi
  rw [← B7_from_spectrum (r := r) rfl rfl]
  refine family_witness (A := A) (d := ![q,r,r,r]) (v := q-r) hc
    (by unfold r; linarith) (by linarith) (fun i => by rw [hg, ite_eq_left rfl]) ?_ hd lo ?_ ?_ ?_
  · intro i l ne
    rw [hg,ite_eq_right (show i.succ ≠ l.succ from fun h => ne (Fin.succ_injective 3 h))]
  · intro i
    fin_cases i <;> first | exact hqr | exact le_rfl
  · simp [Fin.sum_univ_succ,r]; ring
  · intro j
    obtain ⟨V,h⟩ := hb j
    rw [h]
    refine ⟨spectral_herm _ _,?_⟩
    change traceNorm (spectralMat V ![Real.sqrt (q*r), -Real.sqrt (q*r),r,-r]) = _
    rw [spectral_traceNorm]
    simp [Fin.sum_univ_succ,abs_of_nonneg hr,abs_of_nonneg (Real.sqrt_nonneg _)]
    ring

/-- One orthogonal letter. The two residual eigenvalues may vary in order. -/
theorem B8_attainment (hc : 4 ≤ Fintype.card ι) {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    ComparisonWitness ι q (isolated q) := by
  let u := 2*q-1/2
  let r := (1-u)/4
  have hr : 0 ≤ r := by unfold r u; linarith
  have hqr : q ≤ r := by unfold r u; linarith
  obtain ⟨A,hn,_,ho,hd,hb⟩ := B8_family lo hi
  let b := 2*(isolated q - 1/2)
  have e : 1/2 + 3*b/6 = isolated q := by unfold b; ring
  rw [← e]
  refine family_witness (A := A) (d := ![q,r,r,1/4]) (v := u) hc
    (by unfold u; linarith) (by unfold u; linarith) hn ho hd lo ?_ ?_ ?_
  · intro i
    fin_cases i <;> first | exact hqr | exact hi | exact le_rfl
  · simp [Fin.sum_univ_succ,r,u]; ring
  · intro j
    obtain ⟨V,x,y,hx,hy,h⟩ := hb j
    have key := B8_from_spectrum lo hi hx hy rfl
    rw [h]
    refine ⟨spectral_herm _ _,?_⟩
    change traceNorm (spectralMat V ![1/4,-r,x/4,y/4]) = b
    rw [spectral_traceNorm]
    simp [Fin.sum_univ_succ,abs_div,abs_of_nonneg hr]
    unfold b r u
    linarith

end
end Birrell
