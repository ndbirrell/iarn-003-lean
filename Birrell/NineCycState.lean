module

public import Birrell.NineDefs

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Matrix Lat.Trine
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
local notation "Mat" => M 3 3
local notation "Ket" => Fin 3 → ℂ
set_option maxHeartbeats 850000


def debit (α β χ : ℝ) : Mat := Matrix.diagonal ![(α:ℂ),(↑(β-1):ℂ),(χ:ℂ)]

private theorem phase_sums :
    phase 0 + phase 1 + phase 2 = 0 ∧ phase 0^2 + phase 1^2 + phase 2^2 = 0 := by
  have r := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  constructor <;> apply Complex.ext <;> norm_num [phase,Complex.mul_re,Complex.mul_im,sq] <;> nlinarith

theorem debit_eq {a b c α β χ : ℝ} (ha : α = 3*a^2) (hb : β = 3*b^2) (hc : χ = 3*c^2) :
    debit α β χ = letter a b c 0 + letter a b c 1 + letter a b c 2 - pole := by
  subst α β χ
  have e := congrArg (conj : ℂ → ℂ) phase_sums.1
  have f := congrArg (conj : ℂ → ℂ) phase_sums.2
  simp only [map_add,map_zero,map_pow] at e f
  obtain ⟨u,v⟩ := phase_sums
  simp [show phase 0=1 by rfl] at e f u v
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [debit,letter,Lat.Trine.ket,outer,vecMulVec,pole,show phase 0=1 by rfl]
  · ring
  · linear_combination -(a:ℂ)*b*e
  · linear_combination -(a:ℂ)*c*u
  · linear_combination -(a:ℂ)*b*u
  · linear_combination -(b:ℂ)^2 * phase_unit 1 - (b:ℂ)^2 * phase_unit 2
  · linear_combination -(b:ℂ)*c*v
  · linear_combination -(a:ℂ)*c*e
  · linear_combination -(b:ℂ)*c*f
  · linear_combination -(c:ℂ)^2 * phase_unit 1 - (c:ℂ)^2 * phase_unit 2

theorem signed_eq {a b c α β χ : ℝ} (ha : α = 3*a^2) (hb : β = 3*b^2) (hc : χ = 3*c^2)
    (i : Fin 3) :
    Lat.part (letters a b c) i =
      (1/4:ℂ) • (letter a b c i + letter a b c i - debit α β χ) := by
  rw [debit_eq ha hb hc,Lat.part]
  congr 1
  fin_cases i <;> simp [walsh,letters] <;> abel

theorem debit_psd {α β χ : ℝ} (ha : 0 ≤ α) (hb : 1 ≤ β) (hc : 0 ≤ χ) :
    (debit α β χ).PosSemidef := by
  apply posSemidef_diagonal_iff.mpr
  intro i
  fin_cases i <;> apply Complex.zero_le_real.mpr
  · exact ha
  · exact sub_nonneg.mpr hb
  · exact hc

end
end Birrell.Nine
