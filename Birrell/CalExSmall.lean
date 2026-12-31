module

public import Birrell.TenResults

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal.Ex
open Matrix Lat.Trine Monitor Ten
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section

set_option maxHeartbeats 900000


/-- The standard qutrit plane is monitored for population on its normal. -/
def Small (ρ : Fin 4 → M 3 3) (p g : ℝ) : Prop :=
  (∀ i, Density (ρ i)) ∧ paperCost pl ρ = g ∧
  ∃ (E F : Fin 3 → M 3 3) (L : Fin 4 → M 3 3),
    (∀ j, BinaryEffects (E j) (F j)) ∧ NullExclusion L ∧
    paperSuccess ρ E F = p ∧ matchLoss ρ L = 0

theorem ordinary :
    ∃ ρ, Small ρ (1/2 + Real.sqrt 5/8) 0 := by
  obtain ⟨a,b,c,m,n,h,j,k,t,_,q⟩ := coefficients (x:=0) (z:=0)
    le_rfl (by norm_num) le_rfl (by norm_num)
  have g : Lat.win 0 = 1/2 + Real.sqrt 5/8 := by
    have r : Real.sqrt (Lat.sz 0/3) = Real.sqrt 5/4 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num [Lat.sz]) (by positivity),
        div_pow,Real.sq_sqrt (by norm_num)]
      norm_num [Lat.sz]
    rw [Lat.win,r];ring
  refine ⟨letters a b c,densities h,?_,answer m n,answer n (-m),excl,answers j,exclusion,?_,?_⟩
  · rw [Lat.Trine.cost h,k];norm_num
  · rw [success,q rfl,g]
  · rw [loss,t];norm_num [Lat.u,Lat.rad]

def leak (a : ℝ) : Fin 4 → M 3 3 :=
  ![edge, letter a a 0 0, letter a a 0 1, letter a a 0 2]

private theorem spike {a : ℝ} (ha : a^2=1/2) (j : Fin 3) :
    BinaryEffects (1-letter a (-a) 0 j) (letter a (-a) 0 j) := by
  have h : IsStarProjection (letter a (-a) 0 j) := by
    refine ⟨?_,(outer_pos _).isHermitian⟩
    change letter a (-a) 0 j * letter a (-a) 0 j = _
    rw [letter,outer,vecMulVec_mul_vecMulVec,pair_same,
      show a*a + (-a)*(-a) + 0*0 = (1:ℝ) by nlinarith, Complex.ofReal_one,one_smul]
  exact ⟨Lat.star_pos h.one_sub,Lat.star_pos h,sub_add_cancel _ _⟩

theorem leaking {a : ℝ} (ha : a^2=1/2) : Small (leak a) (7/8) (1/4) := by
  have ed : Density edge := letter_density (by norm_num) 0
  have den (i : Fin 3) : Density (letter a a 0 i) := letter_density (by nlinarith) i
  have f (i : Fin 3) : (letter a (-a) 0 i * edge).trace = 0 := by
    rw [trace_mul_comm,edge_pair];norm_num
  have b (i : Fin 3) : (letter a (-a) 0 i * letter a a 0 i).trace = 0 := by
    rw [same];norm_num
  have o {i j : Fin 3} (h : i ≠ j) :
      (letter a (-a) 0 i * letter a a 0 j).trace = 3/4 := by
    rw [off h,show (a*a)^2+(-a*a)^2-a*a*(-a*a)=(3/4:ℝ) by
      rw [neg_mul,← sq,ha]; norm_num]
    norm_num
  have e : (edge * edge).trace = 1 := by
    rw [show edge * edge = edge by
      rw [edge,letter,outer,vecMulVec_mul_vecMulVec,pair_same];norm_num,ed.2]
  have h (i) : Density (leak a i) := by
    fin_cases i
    · exact ed
    · exact den 0
    · exact den 1
    · exact den 2
  refine ⟨h,?_,fun i => 1-letter a (-a) 0 i,letter a (-a) 0,![pl,edge,0,0],spike ha,
    ⟨?_,?_,2,rfl⟩,?_,?_⟩
  · rw [paperCost,pl,Matrix.sub_mul,Matrix.one_mul,trace_sub,trace_sum,
      Matrix.mul_sum,trace_sum]
    norm_num [fun i => (h i).2,Fin.sum_univ_four,leak,e,ed.2,edge_pair,fun i => (den i).2]
  · intro i
    fin_cases i
    · exact Lat.star_pos plane.1
    · exact ed.1
    all_goals exact PosSemidef.zero
  · simp [Fin.sum_univ_four,pl]
  · simp (disch:=decide) [paperSuccess,correctEffect,Fin.sum_univ_four,Fin.sum_univ_three,leak,
      Matrix.sub_mul,trace_sub,f,b,o,ed.2,fun i => (den i).2]
    norm_num
  · norm_num [matchLoss,Fin.sum_univ_four,leak,pl,Matrix.sub_mul,trace_sub,edge_pair,e,ed.2]

end
end Birrell.Cal.Ex
