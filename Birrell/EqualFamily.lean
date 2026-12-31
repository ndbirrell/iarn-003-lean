module

public import Birrell.Parseval
public import Birrell.SpectralSign

/-! The equal-overlap construction of Appendix B, equation (B7).
The preparation matrix is written in Walsh coordinates. In this
basis each signed mean consists of two disjoint weighted swaps. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

namespace EqualFamily

/-- Each column includes the square root of the uniform prior. -/
def cols (a b : ℝ) : M 4 4 :=
  !![(a:ℂ), (a:ℂ), (a:ℂ), (a:ℂ);
     (b:ℂ), (b:ℂ),-(b:ℂ),-(b:ℂ);
     (b:ℂ),-(b:ℂ), (b:ℂ),-(b:ℂ);
     (b:ℂ),-(b:ℂ),-(b:ℂ), (b:ℂ)]

set_option maxHeartbeats 1000000 in
theorem gram (a b : ℝ) (i l : Fin 4) :
    ((cols a b)ᴴ * cols a b) i l =
      if i = l then ((a^2 + 3*b^2 : ℝ) : ℂ) else ((a^2-b^2 : ℝ) : ℂ) := by
  fin_cases i <;> fin_cases l <;>
    simp [cols, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 1000000 in
theorem mean (a b : ℝ) :
    cols a b * (cols a b)ᴴ =
      Matrix.diagonal (fun i => ((![4*a^2,4*b^2,4*b^2,4*b^2] i : ℝ) : ℂ)) := by
  ext i l : 2
  fin_cases i <;> fin_cases l <;>
    simp [cols, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> ring

/-- For each question, form the symmetric and antisymmetric
combinations on the two pairs of coordinates it exchanges. -/
def basis (c : ℝ) : Fin 3 → M 4 4 :=
  ![!![c,c,0,0; c,-(c:ℂ),0,0; 0,0,c,c; 0,0,c,-(c:ℂ)],
    !![c,c,0,0; 0,0,c,c; c,-(c:ℂ),0,0; 0,0,c,-(c:ℂ)],
    !![c,c,0,0; 0,0,c,c; 0,0,c,-(c:ℂ); c,-(c:ℂ),0,0]]

set_option maxHeartbeats 2000000 in
theorem basis_unitary (c : ℝ) (hc : c^2 = 1/2) (j : Fin 3) :
    basis c j ∈ unitary (M 4 4) := by
  have two : 2 * (c:ℂ)^2 = 1 := by exact_mod_cast (show 2*c^2 = 1 by linarith)
  have left : star (basis c j) * basis c j = 1 := by
    change (basis c j)ᴴ * basis c j = 1
    ext i l : 2
    fin_cases j <;> fin_cases i <;> fin_cases l <;>
      simp [basis, Matrix.mul_apply, Fin.sum_univ_succ] <;> linear_combination two
  exact ⟨left,mul_eq_one_comm.mp left⟩

set_option maxHeartbeats 3000000 in
theorem action (a b c : ℝ) (j : Fin 3) :
    walsh (colOuter (cols a b) (cols a b)) j * basis c j =
      basis c j * Matrix.diagonal (fun i => ((![4*a*b,-(4*a*b),4*b^2,-(4*b^2)] i : ℝ) : ℂ)) := by
  ext i l : 2
  fin_cases j <;> fin_cases i <;> fin_cases l <;>
    simp [basis, Matrix.mul_apply, Fin.sum_univ_succ,
      walsh, colOuter, cols] <;> ring

end EqualFamily

open EqualFamily in
/-- The complete scaled Gram matrix, mean spectrum and three signed
spectra in (B7), valid also when the constant eigenvalue vanishes. -/
theorem B7_family {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    let r := (1-q)/3
    ∃ A : M 4 4, (∀ i l, (Aᴴ * A) i l = if i = l then 1/4 else ((↑(q-r) : ℂ)/4)) ∧
      A * Aᴴ = Matrix.diagonal (fun i => ((![q,r,r,r] i : ℝ) : ℂ)) ∧
      ∀ j, ∃ V : unitary (M 4 4), walsh (colOuter A A) j =
        spectralMat V ![Real.sqrt (q*r), -Real.sqrt (q*r),r,-r] := by
  intro r
  have hr : 0 ≤ r := by unfold r; linarith
  have norm : q + 3*r = 1 := by unfold r; ring
  let a := Real.sqrt q / 2
  let b := Real.sqrt r / 2
  have ha : 4*a^2 = q := by unfold a; rw [div_pow,Real.sq_sqrt lo]; ring
  have hb : 4*b^2 = r := by unfold b; rw [div_pow,Real.sq_sqrt hr]; ring
  have hab : 4*a*b = Real.sqrt (q*r) := by unfold a b; rw [Real.sqrt_mul lo]; ring
  refine ⟨cols a b, ?_, ?_, ?_⟩
  · intro i l
    rw [gram, show a^2 + 3*b^2 = 1/4 by linarith, show a^2-b^2 = (q-r)/4 by linarith]
    simp
  · rw [mean, ha, hb]
  · intro j
    let c := Real.sqrt (1/2)
    have hu := basis_unitary c (Real.sq_sqrt (by norm_num)) j
    refine ⟨⟨_,hu⟩, ?_⟩
    have h := action a b c j
    rw [hab, hb] at h
    unfold spectralMat
    rw [← h, Matrix.mul_assoc, show basis c j * (basis c j)ᴴ = 1 from hu.2, Matrix.mul_one]

end
end Birrell

