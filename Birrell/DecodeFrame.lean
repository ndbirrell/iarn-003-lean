module

public import Birrell.DecodeBase

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {q a b : ℝ}

theorem Ordered.nn (h : Ordered q a b) (i) : 0 ≤ spec q a b i := by
  rcases h with ⟨_,_,_,_,_,_⟩
  fin_cases i <;> simp [spec] <;> linarith

theorem spec_sum (q a b : ℝ) : ∑ k, spec q a b k = 1 := by
  simp [spec,Fin.sum_univ_succ]; ring

def coeff (V : unitary (M 4 4)) (i k : Fin 4) := Complex.normSq ((V : M 4 4) i k)

def scaled (s : Fin 4 → ℝ) : M 4 4 := Matrix.diagonal fun k => (Real.sqrt (s k) : ℂ)

def frame (V : unitary (M 4 4)) (s : Fin 4 → ℝ) : M 4 4 :=
  scaled s * (V : M 4 4)ᴴ

theorem scaled_sq {s : Fin 4 → ℝ} (hn : ∀ i, 0 ≤ s i) :
    scaled s * scaled s = Matrix.diagonal fun i => (s i : ℂ) := by
  rw [scaled,diagonal_mul_diagonal]
  simp [← Complex.ofReal_mul,Real.mul_self_sqrt,hn]

theorem scaled_herm (s : Fin 4 → ℝ) : (scaled s)ᴴ = scaled s := by
  simp [scaled]

theorem frame_gram (V : unitary (M 4 4)) {s : Fin 4 → ℝ} (hn : ∀ i, 0 ≤ s i) :
    (frame V s)ᴴ * frame V s = spectralMat V s := by
  rw [frame,conjTranspose_mul,scaled_herm,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc (V : M 4 4),scaled_sq hn]; rfl

theorem frame_mean (V : unitary (M 4 4)) {s : Fin 4 → ℝ} (hn : ∀ i, 0 ≤ s i) :
    frame V s * (frame V s)ᴴ = Matrix.diagonal fun i => (s i : ℂ) := by
  rw [frame,conjTranspose_mul,scaled_herm,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc (scaled s),show (V : M 4 4)ᴴ * V = 1 from V.property.1,
    Matrix.mul_one,scaled_sq hn]

theorem frame_norm (V : unitary (M 4 4)) {s : Fin 4 → ℝ} (hn : ∀ i, 0 ≤ s i) (k i) :
    Complex.normSq (frame V s k i) = coeff V i k * s k := by
  simp [frame,scaled,coeff,Complex.normSq_conj,Complex.normSq_ofReal,
    ← pow_two,Real.sq_sqrt,hn,mul_comm]

theorem gram_diag {ι : Type} [Fintype ι] (A : Matrix ι (Fin 4) ℂ) (i) :
    (Aᴴ*A) i i = ↑(∑ k, Complex.normSq (A k i)) := by
  simp [Matrix.mul_apply,Complex.mul_conj,mul_comm,Complex.ofReal_sum]

theorem coeff_sum (V : unitary (M 4 4)) :
    (∀ i, ∑ k, coeff V i k = 1) ∧ (∀ k, ∑ i, coeff V i k = 1) := by
  constructor
  · intro i
    have h := congrArg (fun X : M 4 4 => X i i) (show (V : M 4 4) * (V : M 4 4)ᴴ = 1 from V.property.2)
    simpa [coeff,Matrix.mul_apply,Complex.star_def,Complex.mul_conj,← Complex.ofReal_sum] using h
  · intro k
    have h := gram_diag (V : M 4 4) k
    rw [show (V : M 4 4)ᴴ * V = 1 from V.property.1,Matrix.one_apply_eq] at h
    simpa only [coeff,Complex.ofReal_re,Complex.one_re] using congrArg Complex.re h.symm

theorem diag_weighted {ι : Type} [Fintype ι] {A : Matrix ι (Fin 4) ℂ} :
    WeightedFour A ↔ ∀ i, (Aᴴ*A) i i = 1/4 := by
  unfold WeightedFour
  simp_rw [gram_diag]
  constructor
  · intro h i; rw [h]; norm_num
  · intro h i
    apply Complex.ofReal_injective; rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]; exact h i

end
end Birrell.Decode
