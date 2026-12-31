module
public import Birrell.FivePlaneBlock

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Birrell.Five
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open Decode.Tilt (P plane)

/-- Four input states. The omitted input is a pole and the other three
are an equatorial trine. -/
def poleLetters (r : ℝ) : Fin 4 → M 4 4 :=
  ![ray 0 0 1, ray 1 0 0, ray (-1/2) (r/2) 0, ray (-1/2) (-r/2) 0]

theorem pole_density {r : ℝ} (h : r^2=3) (i : Fin 4) : Density (poleLetters r i) := by
  fin_cases i <;> simp [poleLetters,Density,ray_trace] <;>
    apply proj_pos <;> apply ray_proj <;> linarith only [h]

theorem pole_cost (r : ℝ) : paperCost P (poleLetters r) = 0 := by
  rw [paperCost,Matrix.mul_sum,trace_sum,Complex.re_sum,Fin.sum_univ_four]
  norm_num [poleLetters,ray_plane,ray_trace]

/-- Complete the three antipodal exclusion effects on the unused plane. -/
def anti (x y : ℝ) : M 4 4 := (2/3:ℂ) • ray (-x) (-y) 0 + (1/3:ℂ) • (1-P)

def poleLoss (r : ℝ) : Fin 4 → M 4 4 :=
  ![0,anti 1 0,anti (-1/2) (r/2),anti (-1/2) (-r/2)]

theorem anti_pos {x y : ℝ} (h : x^2 + y^2 = 1) : (anti x y).PosSemidef := by
  have t : IsStarProjection (ray (-x) (-y) 0) := ray_proj (by linarith)
  exact ((proj_pos t).smul (by
    simpa using Complex.zero_le_real.mpr (show (0:ℝ) ≤ 2/3 by norm_num))).add
    ((proj_pos plane.1.one_sub).smul (by simp))

theorem anti_zero {x y : ℝ} (h : x^2 + y^2 = 1) :
    (anti x y * ray x y 0).trace.re = 0 := by
  rw [anti,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,sub_mul,one_mul,ray_plane,
    sub_self,smul_zero,add_zero,trace_smul,smul_eq_mul]
  norm_num [Complex.mul_re,ray_pair]
  linarith

theorem pole_null {r : ℝ} (h : r^2=3) : NullExclusion (poleLoss r) := by
  refine ⟨?_,?_,⟨0,rfl⟩⟩
  · intro i
    fin_cases i
    · exact Matrix.PosSemidef.zero
    all_goals
      simp only [poleLoss]
      apply anti_pos
      linarith only [h]
  · rw [Fin.sum_univ_four]
    simp [poleLoss,anti,neg_div]
    have z := antipodes r
    simp only [neg_div] at z
    rw [← one_div (2:ℝ),← one_div (3:ℂ)]
    rw [show ray (1/2) (r/2) 0 =
      (3/2:ℂ) • P - (ray (-1) 0 0 + ray (1/2) (-(r/2)) 0) by rw [← z]; abel]
    module

theorem pole_zero {r : ℝ} (h : r^2=3) : matchLoss (poleLetters r) (poleLoss r) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  fin_cases i
  · simp [poleLoss]
  all_goals
    simp only [poleLoss,poleLetters]
    apply anti_zero
    linarith only [h]

/-- Positive answer for the pair containing the pole. -/
def poleAnswers (r t : ℝ) : Fin 3 → M 4 4 :=
  ![ray (2*t/5) 0 (t/5),ray (-t/5) (r*t/5) (t/5),ray (-t/5) (-r*t/5) (t/5)]

theorem pole_binary {r t : ℝ} (h : r^2=3) (g : t^2=5) (j : Fin 3) :
    BinaryEffects (poleAnswers r t j) (1-poleAnswers r t j) := by
  have proj : IsStarProjection (poleAnswers r t j) := by
    fin_cases j <;> simp [poleAnswers] <;> apply ray_proj <;>
      linarith only [h,g,congrArg (fun x => x*t^2) h]
  exact ⟨proj_pos proj,proj_pos proj.one_sub,by abel⟩

theorem pole_success {r : ℝ} (h : r^2=3) (t : ℝ) :
    paperSuccess (poleLetters r) (poleAnswers r t) (fun j => 1-poleAnswers r t j)
      = 1/2+t/8 := by
  simp [paperSuccess,correctEffect,Fin.sum_univ_four,Fin.sum_univ_three,poleLetters,
    poleAnswers,complement_pair,ray_pair]
  linarith only [congrArg (fun x => x*t) h]

theorem plane_witness :
    ∃ (ρ : Fin 4 → M 4 4) (P : M 4 4) (E F : Fin 3 → M 4 4) (L : Fin 4 → M 4 4),
      (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
      (∀ j, BinaryEffects (E j) (F j)) ∧ NullExclusion L ∧ paperCost P ρ = 0 ∧
      matchLoss ρ L = 0 ∧ (7795:ℝ)/10000 ≤ paperSuccess ρ E F := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have g := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  refine ⟨poleLetters (Real.sqrt 3),P,poleAnswers (Real.sqrt 3) (Real.sqrt 5),
    fun j => 1-poleAnswers (Real.sqrt 3) (Real.sqrt 5) j,poleLoss (Real.sqrt 3),
    pole_density h,plane.1,plane.2,pole_binary h g,pole_null h,pole_cost _,pole_zero h,?_⟩
  rw [pole_success h]
  have l : 559/250 ≤ Real.sqrt 5 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [g]
    norm_num
  linarith

end
end Birrell.Five
