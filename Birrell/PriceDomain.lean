module

public import Birrell.LemmaFourSeeds

/-! Comparison constructions in Appendix B. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

theorem projection_rank_trace {P : Mat} (hp : IsStarProjection P) :
    P.trace.re = (P.rank : ℝ) := by
  have hc := hp.one_sub
  have h1 := contraction_trace_le_rank (A := P) ⟨hp.isSelfAdjoint,hp.norm_le⟩
  have h2 := contraction_trace_le_rank (A := 1-P) ⟨hc.isSelfAdjoint,hc.norm_le⟩
  have r := Matrix.rank_mul_ge P (1-P)
  rw [Matrix.mul_sub,Matrix.mul_one,show P * P = P from hp.isIdempotentElem,sub_self,
    Matrix.rank_zero,zero_add] at r
  have h3 : (P.rank : ℝ) + ((1-P).rank : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast r
  simp only [trace_sub,trace_one,Complex.sub_re, Complex.natCast_re] at h2
  linarith

theorem positive_trace_bound {A : Mat} (ha : A.PosSemidef) : ‖A‖ ≤ A.trace.re := by
  let V := ha.isHermitian.eigenvectorUnitary
  let d := ha.isHermitian.eigenvalues
  have hn : ∀ i, 0 ≤ d i := ha.eigenvalues_nonneg
  have eq : A = spectralMat V d := spectral_rep ha.isHermitian
  have h : ‖Matrix.diagonal fun i => (d i : ℂ)‖ ≤ ∑ i, d i := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hn i)).mpr
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn i)]
    exact Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ _)
  rw [eq,spectral_trace,Complex.ofReal_re,spectralMat]
  rw [show (V : Mat)ᴴ = (↑(star V) : Mat) from rfl,CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul]
  exact h

theorem povm_bound {α : Type} [Fintype α] {D : α → Mat}
    (hd : ∀ i, (D i).PosSemidef) (ht : ∑ i, D i = 1) (i : α) :
    ‖D i‖ ≤ Fintype.card ι := by
  have t := Finset.single_le_sum (f := fun j => (D j).trace.re)
    (fun j _ => (Complex.nonneg_iff.mp (hd j).trace_nonneg).1) (Finset.mem_univ i)
  rw [← Complex.re_sum, ← trace_sum, ht, trace_one, Complex.natCast_re] at t
  exact (positive_trace_bound (hd i)).trans t

/-- One presampled component. The last coordinate is the exclusion POVM. -/
abbrev PriceData (ι : Type) :=
  (Fin 4 → Matrix ι ι ℂ) × Matrix ι ι ℂ × (Fin 3 → Matrix ι ι ℂ) ×
  (Fin 3 → Matrix ι ι ℂ) × (Fin 4 → Matrix ι ι ℂ)

def priceDomain (ι : Type) [Fintype ι] [DecidableEq ι] : Set (PriceData ι) :=
  {x | (∀ i, Density (x.1 i)) ∧ IsStarProjection x.2.1 ∧ x.2.1.rank = 3 ∧
    (∀ j, BinaryEffects (x.2.2.1 j) (x.2.2.2.1 j)) ∧ NullExclusion x.2.2.2.2}

def pricePoint (γ : ℝ) (x : PriceData ι) : ℝ × ℝ :=
  (paperCost x.2.1 x.1,paperSuccess x.1 x.2.2.1 x.2.2.2.1 - γ * matchLoss x.1 x.2.2.2.2)

theorem price_domain_bound {x : PriceData ι} (hx : x ∈ priceDomain ι) :
    ‖x‖ ≤ 1 + (Fintype.card ι : ℝ) := by
  obtain ⟨hρ,hp,_,he,hD⟩ := hx
  have he' (j : Fin 3) : ‖x.2.2.1 j‖ ≤ (Fintype.card ι : ℝ) ∧
      ‖x.2.2.2.1 j‖ ≤ (Fintype.card ι : ℝ) := by
    let D : Fin 2 → Mat := ![x.2.2.1 j,x.2.2.2.1 j]
    have hD : ∀ i, (D i).PosSemidef := by
      intro i; fin_cases i
      · exact (he j).1
      · exact (he j).2.1
    have h : ∑ i, D i = 1 := by rw [Fin.sum_univ_two]; exact (he j).2.2
    exact ⟨povm_bound hD h 0,povm_bound hD h 1⟩
  have hle : (Fintype.card ι : ℝ) ≤ 1 + (Fintype.card ι : ℝ) := by linarith
  have none : (1:ℝ) ≤ 1 + (Fintype.card ι : ℝ) := by simp
  simp only [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg (zero_le_one.trans none)]
  refine ⟨?_,hp.norm_le.trans none,fun j => ((he' j).1.trans hle),
    fun j => ((he' j).2.trans hle),fun j => (povm_bound hD.1 hD.2.1 j).trans hle⟩
  intro i
  apply (positive_trace_bound (hρ i).1).trans
  rw [(hρ i).2,Complex.one_re]
  exact none

omit [DecidableEq ι] in
theorem continuous_price_point (γ : ℝ) : Continuous (pricePoint (ι := ι) γ) := by
  have hc (j : Fin 3) (i : Fin 4) :
      Continuous (fun x : PriceData ι => correctEffect x.2.2.1 x.2.2.2.1 j i) := by
    fin_cases j <;> fin_cases i <;> simp [correctEffect] <;> fun_prop
  unfold pricePoint paperCost paperSuccess matchLoss
  fun_prop (disch := exact hc _ _)

end
end Birrell
