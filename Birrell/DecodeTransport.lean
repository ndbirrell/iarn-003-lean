module

public import Birrell.DecodeSign
public import Birrell.DecodeFrame

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

omit [DecidableEq ι] in
theorem gram_spectrum {A : Matrix ι (Fin 4) ℂ} (ha : WeightedFour A) :
    ∃ (q a b : ℝ) (V : unitary (M 4 4)), Ordered q a b ∧
      Aᴴ*A = spectralMat V (spec q a b) := by
  obtain ⟨V,s,h,m,n⟩ := Monitor.density_spectrum_sorted
    (ρ := Aᴴ*A) ⟨posSemidef_conjTranspose_mul_self _,by rw [trace_mul_comm,mean_trace ha]⟩
  have tot := mean_trace ha
  rw [trace_mul_comm,h,spectral_trace,Fin.sum_univ_four] at tot
  have t := congrArg Complex.re tot
  simp only [Complex.ofReal_re,Complex.one_re] at t
  have x := m (show (0:Fin 4) ≤ 1 by decide)
  have y := m (show (1:Fin 4) ≤ 2 by decide)
  have z := m (show (2:Fin 4) ≤ 3 by decide)
  refine ⟨s 2+s 3,s 0-s 1,s 2-s 3,V,?_,?_⟩
  · constructor <;> linarith [(n 2).1,(n 3).1]
  · rw [h]; congr 1
    funext i
    fin_cases i <;> simp [spec] <;> linarith

variable {s : Fin 4 → ℝ} {V : unitary (M 4 4)} {A : Matrix ι (Fin 4) ℂ}
theorem transport (hn : ∀ i, 0 ≤ s i) (he : Aᴴ*A = spectralMat V s) :
    ∃ T : Matrix ι (Fin 4) ℂ, ‖T‖ ≤ 1 ∧ T * frame V s = A ∧ Tᴴ * A = frame V s := by
  have hv : (V : M 4 4)ᴴ * V = 1 := V.property.1
  have hw : (V : M 4 4) * (V : M 4 4)ᴴ = 1 := V.property.2
  have gram : (A*(V : M 4 4))ᴴ * (A*(V : M 4 4)) = Matrix.diagonal (fun k => (s k : ℂ)) := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Aᴴ A,he,spectralMat,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul,Matrix.mul_assoc,hv,Matrix.mul_one]
  obtain ⟨T,h,e,f⟩ := column_polar _ _ hn gram
  have g : T * frame V s = A := by
    unfold frame scaled
    rw [← Matrix.mul_assoc,e,Matrix.mul_assoc,hw,Matrix.mul_one]
  refine ⟨T,h,g,?_⟩
  rw [← g,← Matrix.mul_assoc,frame,scaled,← Matrix.mul_assoc,f]

omit [DecidableEq ι] in
omit [Fintype ι] in
theorem cmp_column (T : Matrix ι (Fin 4) ℂ) (X : M 4 4) (i) :
    pureLetters (T*X) i = T * colOuter X X i * Tᴴ := by
  let v : M 4 1 := of fun k _ => X k i
  have a : colOuter X X i = v*vᴴ := by ext; simp [colOuter,v,Matrix.mul_apply]
  have b : pureLetters (T*X) i = (T*v)*(T*v)ᴴ := by
    ext; simp [v,pureLetters,Matrix.mul_apply,mul_comm]
  rw [a,b,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] [Fintype ι] in
theorem cmp_walsh (T : Matrix ι (Fin 4) ℂ) (X : M 4 4) (j) :
    walsh (pureLetters (T*X)) j = T * walsh (colOuter X X) j * Tᴴ := by
  fin_cases j <;> simp [walsh,cmp_column,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul]

theorem cmp_bound {O : Mat} (hO : BinaryObservable O) {T : Matrix ι (Fin 4) ℂ} (ht : ‖T‖ ≤ 1)
    (X : M 4 4) (j) :
    |(O * walsh (pureLetters (T*X)) j).trace.re| ≤ bias X j := by
  rw [cmp_walsh,compression_pairing]
  have h := hO.compress ht
  have g : BinaryObservable (-(Tᴴ * O * T)) := ⟨h.1.neg,by rw [norm_neg]; exact h.2⟩
  have b := trace_le_traceNorm (column_herm X j) g.bounded
  rw [neg_mul,trace_neg,Complex.neg_re] at b
  exact abs_le.mpr ⟨neg_le.mp b,trace_le_traceNorm (column_herm X j) h.bounded⟩

theorem same_bias {X Y T : M 4 4} (ht : ‖T‖ ≤ 1) (e : T*X=Y) (f : Tᴴ*Y=X) :
    bias X = bias Y := by
  have step {B D W : M 4 4} (hw : ‖W‖ ≤ 1) (h : W*B=D) (j) : bias D j ≤ bias B j := by
    obtain ⟨U,hu⟩ := column_sign D j
    have r := cmp_bound hu.observable hw B j
    rw [h] at r
    rw [bias,← hu.optimal]
    exact (le_abs_self _).trans r
  exact funext fun j => le_antisymm (step (by rw [Matrix.l2_opNorm_conjTranspose]; exact ht) f j)
    (step ht e j)

end
end Birrell.Decode
