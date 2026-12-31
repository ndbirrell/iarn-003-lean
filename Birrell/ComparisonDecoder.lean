module

public import Birrell.ComparisonGame

/-! Comparison constructions in Appendix B. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- A sign completion also covers singular signed means. -/
theorem attaining_pair {A : Mat} (hh : A.IsHermitian) :
    ∃ E F : Mat, BinaryEffects E F ∧ ((E - F) * A).trace.re = traceNorm A := by
  let V := hh.eigenvectorUnitary
  let d := hh.eigenvalues
  let s := fun i => if 0 ≤ d i then (1:ℝ) else -1
  have signs (i) : s i = 1 ∨ s i = -1 := by unfold s; split <;> simp
  have eq (i) : s i * d i = |d i| := by
    unfold s
    split
    · rename_i h; rw [abs_of_nonneg h,one_mul]
    · rename_i h; rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  obtain ⟨he,hd⟩ := reflection_effects (spectral_herm V s) (spectral_refl V signs)
  refine ⟨_,_,he,?_⟩
  rw [hd, spectral_rep hh, sign_product V eq]
  rfl

/-- Restore the factor four in the column projectors. -/
def letters4 (A : M 4 4) (i : Fin 4) : M 4 4 := (4 : ℂ) • colOuter A A i

theorem letters4_prior (A : M 4 4) : withPrior (letters4 A) = colOuter A A := by
  funext i
  norm_num [withPrior, letters4, smul_smul]

theorem letters4_trace {A : M 4 4} (hn : ∀ i, (Aᴴ * A) i i = 1/4) (i : Fin 4) :
    (colOuter A A i).trace = 1/4 := by
  rw [← hn i]
  simp [Matrix.trace,Matrix.mul_apply,colOuter,mul_comm]

theorem letters4_pure {A : M 4 4} (hn : ∀ i, (Aᴴ * A) i i = 1/4) (i : Fin 4) :
    Density (letters4 A i) ∧ letters4 A i * letters4 A i = letters4 A i := by
  have h := letters4_trace hn i
  let B : M 4 1 := of fun a _ => A a i
  have e : colOuter A A i = B * Bᴴ := by
    ext a b
    simp [B,Matrix.mul_apply,colOuter]
  have z : Bᴴ * B = (1/4 : ℂ) • (1 : M 1 1) := by
    ext a b
    fin_cases a; fin_cases b
    simpa [B,Matrix.mul_apply] using hn i
  unfold letters4
  refine ⟨⟨?_,by rw [trace_smul,h]; norm_num⟩,?_⟩
  · rw [e]
    exact (posSemidef_self_mul_conjTranspose B).smul (by norm_num)
  · rw [e,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc, Matrix.mul_assoc B Bᴴ,
      z, Matrix.mul_smul, Matrix.mul_one,Matrix.smul_mul, smul_smul, smul_smul]
    norm_num

theorem letters4_decoder {A : M 4 4} {b : ℝ} (hn : ∀ i, (Aᴴ * A) i i = 1/4)
    (hb : ∀ j, (walsh (colOuter A A) j).IsHermitian ∧
        traceNorm (walsh (colOuter A A) j) = b) :
    BestDecoder (letters4 A) (1/2 + 3*b/6) := by
  have form {E F : Fin 3 → M 4 4} (he : ∀ j, BinaryEffects (E j) (F j)) :
      paperSuccess (letters4 A) E F =
      1/2 + (∑ j, ((E j - F j) * walsh (colOuter A A) j).trace.re)/6 := by
    rw [paper_success_eq,binarySuccess,letters4_prior]
    exact born_formula (letters4_trace hn) (fun j => (he j).2.2)
  constructor
  · choose E F he hr using fun j => attaining_pair (hb j).1
    refine ⟨E,F,he,?_⟩
    rw [form he]
    simp [hr,fun j => (hb j).2]
  · rintro _ ⟨E,F,he,rfl⟩
    rw [form he]
    have bound := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      (trace_le_traceNorm (hb j).1 (he j).bounded).trans_eq (hb j).2)
    simp at bound
    linarith

end
end Birrell
