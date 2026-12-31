module

public import Birrell.LatWitnessEffects
public import Birrell.LatWitnessScalar

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat.Trine
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


local notation "Mat" => M 3 3
set_option maxHeartbeats 900000

def pole := letter 0 1 0 0
def letters (a b c : ℝ) : Fin 4 → Mat :=
  ![pole, letter a b c 0, letter a b c 1, letter a b c 2]

theorem densities {a b c : ℝ} (h : a^2+b^2+c^2 = 1) (i : Fin 4) :
    Density (letters a b c i) := by
  fin_cases i
  · exact letter_density (a:=0) (b:=1) (c:=0) (by norm_num) 0
  · exact letter_density h 0
  · exact letter_density h 1
  · exact letter_density h 2

theorem cost {a b c : ℝ} (h : a^2+b^2+c^2 = 1) :
    paperCost pl (letters a b c) = 3*c^2/4 := by
  have d (i : Fin 4) := (densities h i).2
  rw [paperCost,pl,Matrix.sub_mul,Matrix.one_mul,trace_sub,Matrix.mul_sum,trace_sum,trace_sum]
  simp only [d]
  simp only [Fin.sum_univ_four,letters,pole,Matrix.cons_val_zero,Matrix.cons_val_one]
  norm_num [edge_pair,sq,Complex.mul_re]
  ring

theorem loss (a b c : ℝ) :
    matchLoss (letters a b c) excl = (a-b-c)^2 := by
  simp [matchLoss,Fin.sum_univ_four,letters,excl,avoid,trace_smul,
    smul_eq_mul,same,sq,Complex.mul_re,Complex.mul_im]
  ring

theorem answer_pole (m n : ℝ) (j : Fin 3) : (answer m n j * pole).trace.re = n^2 := by
  rw [answer,pole,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,edge_pair]
  by_cases h : j = 0
  · subst j;norm_num [same,sq,Complex.mul_re]
  · norm_num [off h,sq,Complex.mul_re]

theorem answer_same (a b c m n : ℝ) (j : Fin 3) :
    (answer m n j * letter a b c j).trace.re = (m*a+n*b)^2+c^2/2 := by
  rw [answer,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,edge_pair,same]
  norm_num [smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.div_re,sq]
  ring

theorem answer_other {i j : Fin 3} (h : j ≠ i) (a b c m n : ℝ) :
    (answer m n j * letter a b c i).trace.re = (m*a)^2+(n*b)^2-m*a*(n*b)+c^2/2 := by
  rw [answer,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,edge_pair,off h]
  norm_num [smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.div_re,sq]
  ring

theorem success (a b c m n : ℝ) :
    paperSuccess (letters a b c) (answer m n) (answer n (-m)) = rate a b c m n := by
  simp (disch:=decide) [paperSuccess,correctEffect,Fin.sum_univ_four,Fin.sum_univ_three,letters,
    answer_pole,answer_same,answer_other,rate]
  ring

end
end Birrell.Lat.Trine

namespace Birrell.Lat
open Matrix Trine
noncomputable section

/-- A coherent three-dimensional cyclic realization of the leakage and
loss in Appendix A. The binary measurements only use the qubit plane,
with fair answers on the third coordinate. -/
theorem witness_exact {d : ℕ} (hd : 3 ≤ d) {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/200)
    (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    ∃ (ρ : Fin 4 → M d d) (P : M d d) (E F : Fin 3 → M d d) (L : Fin 4 → M d d),
      (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
      (∀ j, BinaryEffects (E j) (F j)) ∧ NullExclusion L ∧ paperCost P ρ = x ∧
      win z - x/2 ≤ paperSuccess ρ E F ∧
      matchLoss ρ L = (u z * Real.sqrt (1-4*x/3) - 2*Real.sqrt (x/3))^2 ∧
      (x=0 → paperSuccess ρ E F = win z) := by
  obtain ⟨a,b,c,m,n,h,j,k,t,r,o⟩ := coefficients hx hx' hz hz'
  obtain ⟨ρ,P,E,F,L,g,p,rk,bits,null,cs,ms,ps⟩ :=
    Trine.pad_game hd (densities h) plane.1 plane.2 (answers j) exclusion
  rw [Trine.cost h,k] at cs
  rw [Trine.loss,t] at ms
  rw [Trine.success] at ps
  refine ⟨ρ,P,E,F,L,g,p,rk,bits,null,by linarith only [cs],r.trans_eq ps.symm,ms,?_⟩
  exact fun e => ps.trans (o e)

theorem witness {d : ℕ} (hd : 3 ≤ d) {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/200)
    (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    ∃ (ρ : Fin 4 → M d d) (P : M d d) (E F : Fin 3 → M d d) (L : Fin 4 → M d d),
      (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
      (∀ j, BinaryEffects (E j) (F j)) ∧ NullExclusion L ∧ paperCost P ρ = x ∧
      win z - x/2 ≤ paperSuccess ρ E F ∧
      matchLoss ρ L = (u z * Real.sqrt (1-4*x/3) - 2*Real.sqrt (x/3))^2 := by
  obtain ⟨ρ,P,E,F,L,g,p,rk,bits,null,cs,r,ms,_⟩ := witness_exact hd hx hx' hz hz'
  exact ⟨ρ,P,E,F,L,g,p,rk,bits,null,cs,r,ms⟩

end
end Birrell.Lat
