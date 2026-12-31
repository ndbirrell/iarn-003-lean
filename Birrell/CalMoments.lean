module

public import Birrell.CalFactors
public import Birrell.CalPower

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}

open Ten
set_option maxHeartbeats 1700000

theorem revised_moment : revised.K high < 0.999978914 := by
  apply lt_of_le_of_lt (revised_valid.upper high_range
    ![0.99963290835,0.99997690565,0.99999385473,0.99996164304] 1.00134427263 ?_ ?_)
  · have a : 2.236067 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    norm_num [Plan.mass,revised,Fin.sum_univ_succ,high,ordinary]
    linarith
  · intro i; rw [Plan.G,revised_margin]
    fin_cases i <;> norm_num [revised,B,C]
  · rw [Plan.G,revised_margin]
    norm_num [revised,B,C]

theorem audited_moment : audited.K (7/8) < 0.999930742 := by
  apply lt_of_le_of_lt (audited_valid.upper (p:=7/8) (by constructor <;> norm_num)
    ![0.99973172386,0.99998204849,0.99999594142,0.99997836444,0.99999896824,0.99999581612]
    1.00098306358 ?_ ?_)
  · norm_num [Plan.mass,audited,Fin.sum_univ_succ]
  · intro i; rw [Plan.G,audited_margin]
    fin_cases i <;> norm_num [audited,B,C]
  · rw [Plan.G,audited_margin]
    norm_num [audited,B,C]

def missRate (P : Plan n) (s : ℝ) (N : ℕ) :=
  miss (P.mass s) P.mult 100000 N

theorem high_miss : missRate revised high 1000000 < 0.00000022 :=
  (miss_bound (revised_valid.mass_nn high_range) revised_valid.mult_pos (by norm_num) _).trans_lt
    (high_power (revised_valid.K_nn high_range) revised_moment.le)

theorem blind_miss :
    missRate audited (7/8) 1000000 < 0.0000000000000000000000000003 := by
  have t : (7/8:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  exact (miss_bound (audited_valid.mass_nn t) audited_valid.mult_pos (by norm_num) _).trans_lt
    (blind_power (audited_valid.K_nn t) audited_moment.le)

end
end Birrell.Cal
