module

public import Birrell.LatDefs

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat.Trine
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


open scoped ComplexConjugate
local notation "Mat" => M 3 3
local notation "Ket" => Fin 3 → ℂ

def phase (j : Fin 3) : ℂ :=
  ![1,⟨-1/2, Real.sqrt 3/2⟩,⟨-1/2,-Real.sqrt 3/2⟩] j

theorem phase_unit (j : Fin 3) : conj (phase j) * phase j = 1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  fin_cases j <;> apply Complex.ext <;> norm_num [phase,Complex.mul_re,Complex.mul_im] <;> nlinarith

theorem phase_off {i j : Fin 3} (h : i ≠ j) :
    (conj (phase i) * phase j).re = -1/2 := by
  have t := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  fin_cases i <;> fin_cases j <;> first | exact False.elim (h rfl) |
    norm_num [phase,Complex.mul_re]
  all_goals nlinarith

def ket (a b c : ℝ) (i : Fin 3) : Ket :=
  ![(a:ℂ),b * phase i,c * conj (phase i)]

def outer (v : Ket) : Mat := vecMulVec v (star v)
def letter (a b c : ℝ) (i : Fin 3) := outer (ket a b c i)

theorem outer_pos (v : Ket) : (outer v).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem pair (a b c d e f : ℝ) (i j : Fin 3) :
    star (ket a b c i) ⬝ᵥ ket d e f j =
      ↑(a*d) + ↑(b*e)*(conj (phase i)*phase j) +
        ↑(c*f)*(phase i*conj (phase j)) := by
  simp [dotProduct,Fin.sum_univ_three,ket]
  ring

theorem pair_same (a b c d e f : ℝ) (i : Fin 3) :
    star (ket a b c i) ⬝ᵥ ket d e f i = ↑(a*d + b*e + c*f) := by
  rw [pair,phase_unit,mul_comm (phase i),phase_unit]
  push_cast;ring

theorem letter_density {a b c : ℝ} (t : a^2+b^2+c^2 = 1) (j : Fin 3) :
    Density (letter a b c j) := by
  refine ⟨outer_pos _,?_⟩
  rw [letter,outer,trace_vecMulVec,dotProduct_comm,pair_same]
  simp only [← sq,t,Complex.ofReal_one]

theorem outer_trace (x y : Ket) :
    (outer x * outer y).trace = (star x ⬝ᵥ y) * (star y ⬝ᵥ x) := by
  rw [outer,outer,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul,
    smul_eq_mul,dotProduct_comm x]

theorem same (a b c d e f : ℝ) (i : Fin 3) :
    (letter a b c i * letter d e f i).trace = ↑((a*d+b*e+c*f)^2) := by
  rw [letter,letter,outer_trace,pair_same,pair_same]
  push_cast;ring

theorem off {i j : Fin 3} (h : i ≠ j) (a b d e f : ℝ) :
    (letter a b 0 i * letter d e f j).trace = ↑((a*d)^2+(b*e)^2-a*d*(b*e)) := by
  rw [letter,letter,outer_trace,pair,pair]
  let v := conj (phase i) * phase j
  have c : conj (phase j)*phase i = conj v := by simp [v,mul_comm]
  have s : v+conj v = -1 := by
    apply Complex.ext
    · have a : v.re = -1/2 := phase_off h
      rw [Complex.add_re,Complex.conj_re,a,Complex.neg_re,Complex.one_re];ring
    · simp
  have t : v * conj v = 1 := by
    rw [← c, show v*(conj (phase j) * phase i) =
      (conj (phase i)*phase i) * (conj (phase j)*phase j) by unfold v;ring,
      phase_unit,phase_unit,one_mul]
  rw [c]
  change (↑(a*d)+↑(b*e)*v+_) * (↑(d*a)+↑(e*b)*conj v+_) = _
  push_cast
  linear_combination (a:ℂ)*d*b*e*s + (b:ℂ)^2*e^2*t

end
end Birrell.Lat.Trine
