module

public import Birrell.CalFactors

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal Ten
noncomputable section

set_option maxHeartbeats 1600000

/-! The five columns of Appendix G. Cal.revised and Cal.audited are
already defined for the counterexamples in Appendix F. -/

def baseline3 : Plan 3 where
  freq := ![0.76,0.11,0.115,0.015]
  weight := ![1,4*(2/5),B 6.259 0.1,C (0.876-0.782533) 0.2]
  target := ![0.21406,0.001,0.00005,0.003]
  threshold := 1-A 0.782533 6.259 (0.876-0.782533) 0.1 0.2 0.000001 0.0001
  stake := 0.0024

def baseline8 : Plan 3 where
  freq := ![0.75,0.09,0.12,0.04]
  weight := ![1,4*(2/5),B 6.259 0.1,C (3*(1-0.782533)) 0.05]
  target := ![0.21406,0.001,0.0001,0.0005]
  threshold := 1-A 0.782533 6.259 (3*(1-0.782533)) 0.1 0.05 0.000001 0.000001
  stake := 0.0015

def revised8 : Plan 3 where
  freq := ![0.78,0.098,0.092,0.030]
  weight := ![1,4*(2/5),B 4.057 0.09,C (3*(1-0.782595)) 0.043]
  target := ![0.21406,0.001,0.0001,0.0005]
  threshold := 1-A 0.782595 4.057 (3*(1-0.782595)) 0.09 0.043 0.000001 0.000001
  stake := 0.00215

/-- All factors at loss one exceed the displayed floor, and the margin
per million lies within half a unit in the last displayed place. -/
def Checks {n : ℕ} (P : Plan n) (floor ppm : ℝ) : Prop :=
  (∀ i, floor < P.G i 1) ∧
  (ppm-0.005 < P.margin * 1000000 ∧ P.margin * 1000000 < ppm+0.005) ∧
  (∀ i, P.target i ∈ Set.Ioo (0:ℝ) 1)

theorem baseline3_checks : Checks baseline3 0.856 985.74 := by
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [Plan.G,Plan.margin,Fin.sum_univ_succ,baseline3,A,B,C]
  · norm_num [Plan.margin,Fin.sum_univ_succ,baseline3,A,B,C]
  · intro i; fin_cases i <;> norm_num [baseline3]

theorem baseline3_valid : baseline3.Valid := by
  refine ⟨?_,?_,?_,by norm_num [baseline3],fun i => lt_trans (by norm_num : (0:ℝ)<0.856)
    (baseline3_checks.1 i)⟩
  · intro i; fin_cases i <;> norm_num [baseline3]
  · norm_num [Fin.sum_univ_succ,baseline3]
  · intro i; fin_cases i <;> norm_num [baseline3,B,C]

theorem baseline8_checks : Checks baseline8 0.913 686.54 := by
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [Plan.G,Plan.margin,Fin.sum_univ_succ,baseline8,A,B,C]
  · norm_num [Plan.margin,Fin.sum_univ_succ,baseline8,A,B,C]
  · intro i; fin_cases i <;> norm_num [baseline8]

theorem baseline8_valid : baseline8.Valid := by
  refine ⟨?_,?_,?_,by norm_num [baseline8],fun i => lt_trans (by norm_num : (0:ℝ)<0.913)
    (baseline8_checks.1 i)⟩
  · intro i; fin_cases i <;> norm_num [baseline8]
  · norm_num [Fin.sum_univ_succ,baseline8]
  · intro i; fin_cases i <;> norm_num [baseline8,B,C]

theorem revised8_checks : Checks revised8 0.896 892.99 := by
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [Plan.G,Plan.margin,Fin.sum_univ_succ,revised8,A,B,C]
  · norm_num [Plan.margin,Fin.sum_univ_succ,revised8,A,B,C]
  · intro i; fin_cases i <;> norm_num [revised8]

theorem revised8_valid : revised8.Valid := by
  refine ⟨?_,?_,?_,by norm_num [revised8],fun i => lt_trans (by norm_num : (0:ℝ)<0.896)
    (revised8_checks.1 i)⟩
  · intro i; fin_cases i <;> norm_num [revised8]
  · norm_num [Fin.sum_univ_succ,revised8]
  · intro i; fin_cases i <;> norm_num [revised8,B,C]

theorem revised_checks : Checks revised 0.814 1107.52 := by
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [Plan.G,Plan.margin,Fin.sum_univ_succ,revised,A,B,C]
  · norm_num [Plan.margin,Fin.sum_univ_succ,revised,A,B,C]
  · intro i; fin_cases i <;> norm_num [revised]

theorem audited_checks : Checks audited 0.554 1078.86 := by
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [Plan.G,Plan.margin,Fin.sum_univ_succ,audited,A,B,C]
  · norm_num [Plan.margin,Fin.sum_univ_succ,audited,A,B,C]
  · intro i; fin_cases i <;> norm_num [audited]

end
end Birrell.Stat
