module

public import Birrell.CalPlan

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}

open Ten
set_option maxHeartbeats 1500000

def ordinary := 1/2 + Real.sqrt 5/8
def high := (4/5)*ordinary+7/40

theorem ordinary_range : ordinary ∈ Set.Icc (0:ℝ) 1 := by
  have k := Real.sqrt_nonneg 5
  have t : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  constructor <;> unfold ordinary <;> linarith

theorem high_range : high ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := ordinary_range
  constructor <;> unfold high <;> linarith

theorem high_lower : 0.7986 < high := by
  have k : 2.236 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold high ordinary
  linarith

/-- Exact revised and audit columns of the design table. -/
def revised : Plan 3 where
  freq := ![0.79,0.10,0.098,0.012]
  weight := ![1,4*(2/5),B 6.028 0.12,C (7/8-0.782435) 0.18]
  target := ![0.21406,0.001,0.00005,0.003]
  threshold := 1-A 0.782435 6.028 (7/8-0.782435) 0.12 0.18 0.000001 0.0001
  stake := 0.0027

def audited : Plan 5 where
  freq := ![0.60,0.07,0.08,0.012,0.22,0.018]
  weight := ![1,4*(2/5),B 6.028 0.15,C (7/8-0.782435) 0.2,
    6.028*(2+1/0.15)/0.8,(7/8-0.782435)*(2+1/0.2)/0.8]
  target := ![0.21406,0.001,0.00005,0.003,0.000001,0.0001]
  threshold := 1-0.782435
  stake := 0.0015

theorem revised_margin : revised.margin = 33225737/30000000000 := by
  norm_num [Plan.margin,Fin.sum_univ_succ,revised,A,B,C]

theorem audited_margin : audited.margin = 25892599/24000000000 := by
  norm_num [Plan.margin,Fin.sum_univ_succ,audited,B,C]

theorem revised_valid : revised.Valid := by
  refine ⟨?_,?_,?_,by norm_num [revised],?_⟩
  · intro i; fin_cases i <;> norm_num [revised]
  · norm_num [Fin.sum_univ_succ,revised]
  · intro i; fin_cases i <;> norm_num [revised,B,C]
  · intro i; rw [Plan.G,revised_margin]
    fin_cases i <;> norm_num [revised,B,C]

theorem audited_valid : audited.Valid := by
  refine ⟨?_,?_,?_,by norm_num [audited],?_⟩
  · intro i; fin_cases i <;> norm_num [audited]
  · norm_num [Fin.sum_univ_succ,audited]
  · intro i; fin_cases i <;> norm_num [audited,B,C]
  · intro i; rw [Plan.G,audited_margin]
    fin_cases i <;> norm_num [audited,B,C]


end
end Birrell.Cal
