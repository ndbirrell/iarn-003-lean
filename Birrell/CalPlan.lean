module

public import Birrell.CalPaths

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}

/-- A design with one binary branch (index zero) and n others. -/
structure Plan (n : ℕ) where
  freq : Fin (n+1) → ℝ
  weight : Fin (n+1) → ℝ
  target : Fin (n+1) → ℝ
  threshold : ℝ
  stake : ℝ

namespace Plan
variable (P : Plan n)

def margin := P.threshold - ∑ i, P.weight i * P.target i

def G (i : Fin (n+1)) (x : ℝ) :=
  1 + P.stake*(P.margin + P.weight i/P.freq i*(P.target i - x))

/-- In both examples all branches except the binary one have loss
zero. None is a binary error. Some i is a loss-free start on branch i. -/
def mass (p : ℝ) : Option (Fin (n+1)) → ℝ
  | none => P.freq 0*(1-p)
  | some i => P.freq i*(if i=0 then p else 1)

def mult : Option (Fin (n+1)) → ℝ
  | none => P.G 0 1
  | some i => P.G i 0

def K (p : ℝ) := inverseMoment (P.mass p) P.mult

def Valid : Prop :=
  (∀ i, 0 < P.freq i) ∧ (∑ i, P.freq i) = 1 ∧ (∀ i, 0 < P.weight i) ∧
  0 < P.stake ∧ (∀ i, 0 < P.G i 1)

variable {P} {p : ℝ}

theorem Valid.mult_pos (v : P.Valid) (i) : 0 < P.mult i := by
  rcases i with _|i
  · exact v.2.2.2.2 0
  · change 0 < P.G i 0
    have a := v.2.2.2.2 i
    have b := mul_pos v.2.2.2.1 (div_pos (v.2.2.1 i) (v.1 i))
    unfold G at *
    linarith

theorem Valid.mass_nn (v : P.Valid) (p1 : p ∈ Set.Icc (0:ℝ) 1) (i) : 0 ≤ P.mass p i := by
  rcases i with _|i
  · exact mul_nonneg (v.1 _).le (sub_nonneg.mpr p1.2)
  · exact mul_nonneg (v.1 _).le (ite_nonneg p1.1 zero_le_one)

theorem Valid.mass_one (v : P.Valid) (p : ℝ) : ∑ i, P.mass p i = 1 := by
  rw [Fintype.sum_option]
  have r (i : Fin (n+1)) :
      P.mass p (some i) = P.freq i - if i=0 then P.freq i*(1-p) else 0 := by
    by_cases h : i=0
    · simp [mass,h]; ring
    · simp [mass,h]
  simp_rw [r,Finset.sum_sub_distrib,v.2.1]
  simp [mass]

theorem Valid.K_nn (v : P.Valid) (p1 : p ∈ Set.Icc (0:ℝ) 1) : 0 ≤ P.K p := by
  unfold K inverseMoment
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (v.mass_nn p1 i) (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem inv_upper {x u : ℝ} (pos : 0 < x) (h : 0 < u ∧ 1 ≤ u^2*x) :
    (Real.sqrt x)⁻¹ ≤ u := by
  apply (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr pos)).mpr
  apply (sq_le_sq₀ (by norm_num) (mul_nonneg h.1.le (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt pos.le,one_pow]
  exact h.2

theorem Valid.upper (v : P.Valid) (p1 : p ∈ Set.Icc (0:ℝ) 1)
    (u : Fin (n+1) → ℝ) (r : ℝ)
    (zero : ∀ i, 0 < u i ∧ 1 ≤ (u i)^2*P.G i 0)
    (one : 0 < r ∧ 1 ≤ r^2*P.G 0 1) :
    P.K p ≤ P.mass p none*r + ∑ i, P.mass p (some i)*u i := by
  unfold K inverseMoment
  rw [Fintype.sum_option]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (inv_upper (v.mult_pos none) one) (v.mass_nn p1 _)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (inv_upper (v.mult_pos (some i)) (zero i)) (v.mass_nn p1 _)

theorem mass_mix (P : Plan n) (s p q : ℝ) (i) :
    P.mass (s*p+(1-s)*q) i = s*P.mass p i+(1-s)*P.mass q i := by
  rcases i with _|i
  · unfold mass; ring
  · by_cases e : i=0 <;> simp [mass,e] <;> ring

end Plan

end
end Birrell.Cal
