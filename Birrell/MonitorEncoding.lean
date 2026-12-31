module

public import Birrell.MonitorBase

/-! Auxiliary encodings at a fixed pass spectrum. Leftover probability may be invalid. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}

theorem spec_pos (V : unitary (M d d)) {s : Fin d → ℝ} (hs : ∀ i, 0 ≤ s i) :
    (spectralMat V s).PosSemidef := by
  have h : (Matrix.diagonal fun i => (s i : ℂ)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (hs i)
  exact h.mul_mul_conjTranspose_same _

def axis (V : unitary (M d d)) (a : Fin d) : M d d :=
  spectralMat V (fun i => if i = a then 1 else 0)

theorem axis_density (V : unitary (M d d)) (a : Fin d) : Density (axis V a) := by
  refine ⟨spec_pos _ (fun i => by split <;> norm_num),?_⟩
  rw [axis,spectral_trace]
  simp

theorem axis_action (V : unitary (M d d)) (s : Fin d → ℝ) (a : Fin d) :
    spectralMat V s * axis V a = (s a : ℂ) • axis V a := by
  unfold axis
  rw [spectral_mul,spectralMat,spectralMat,← Matrix.smul_mul,← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases h : i = j
  · subst j
    by_cases k : i = a <;> simp [k]
  · simp [h]

private theorem spec_sum (V : unitary (M d d)) (f : Fin D → Fin d → ℝ) :
    (∑ j, spectralMat V (f j)) = spectralMat V (fun i => ∑ j, f j i) := by
  simp only [spectralMat,← Matrix.sum_mul,← Matrix.mul_sum]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [h,Matrix.sum_apply]

private theorem spec_sub (V : unitary (M d d)) (s t : Fin d → ℝ) :
    spectralMat V s - spectralMat V t = spectralMat V (fun i => s i - t i) := by
  simp only [spectralMat,← Matrix.sub_mul,← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [h]

theorem aux_encoding (hd : D < d) (V : unitary (M d d))
    {s : Fin d → ℝ} (hb : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) :
    ∃ F σ : Fin D → M d d, Detector (spectralMat V s) F σ ∧
      ∀ j, (F j * σ j).trace.re = 1 - s (slot hd j) := by
  let f := fun (j : Fin D) (i : Fin d) => if i = slot hd j then 1 - s i else 0
  refine ⟨fun j => spectralMat V (f j),fun j => axis V (slot hd j),
    ⟨spec_pos _ (fun i => (hb i).1),?_,?_,fun j => axis_density _ _⟩,?_⟩
  · intro j
    exact spec_pos _ fun i => by unfold f; split; exact sub_nonneg.mpr (hb i).2; exact le_rfl
  · have one : spectralMat V (fun _ => 1) = 1 := by
      simp only [spectralMat, Complex.ofReal_one, diagonal_one,Matrix.mul_one]
      exact V.property.2
    rw [spec_sum, ← one, spec_sub, spec_sub]
    apply spec_pos
    intro i
    apply sub_nonneg.mpr
    by_cases ex : ∃ j, i = slot hd j
    · obtain ⟨j,rfl⟩ := ex
      rw [Finset.sum_eq_single j]
      · simp [f]
      · intro k _ hkj
        have hne : slot hd j ≠ slot hd k := by
          intro h
          have e := congrArg Fin.val h
          simp [slot] at e
          exact hkj (Fin.ext e.symm)
        simp [f,hne]
      · simp
    · push Not at ex
      simpa [f,ex] using (sub_nonneg.mpr (hb i).2)
  · intro j
    rw [axis_action, trace_smul,(axis_density _ _).2]
    simp [f]

theorem detector_complement {S : M d d} {F σ : Fin D → M d d}
    (h : Detector S F σ) : (1-S).PosSemidef := by
  have hf : (∑ j, F j).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun j _ => (h.2.1 j).nonneg)
  simpa using h.2.2.1.add hf

theorem aux_error_eq {π : Fin D → ℝ} (hp : Prior π) (hd : D < d)
    {s : Fin d → ℝ} {F σ : Fin D → M d d}
    (h : ∀ j, (F j * σ j).trace.re = 1 - s (slot hd j)) :
    auxError π F σ = ∑ j, π j * s (slot hd j) := by
  simp only [auxError,h,mul_sub,mul_one,Finset.sum_sub_distrib,hp.2.2]
  ring

end
end Birrell.Monitor
