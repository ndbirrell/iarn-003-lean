module

public import Birrell.StatDesign

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal Ten
noncomputable section

set_option maxHeartbeats 1600000

variable {n : ℕ}

/-- Unit loss replaces the same fraction of each branch. -/
def timeoutMargin (P : Plan n) (r : ℝ) :=
  P.threshold - ∑ j, P.weight j * ((1-r)*P.target j + r*1)

def timeoutSlope (P : Plan n) :=
  (∑ j, P.weight j) - ∑ j, P.weight j * P.target j

theorem timeout_formula (P : Plan n) (r : ℝ) :
    timeoutMargin P r = P.margin - r*timeoutSlope P := by
  unfold timeoutMargin Plan.margin timeoutSlope
  have e (j) : P.weight j * ((1-r)*P.target j + r*1) =
      P.weight j * P.target j + r*(P.weight j - P.weight j * P.target j) := by ring
  simp_rw [e,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_sub_distrib]
  ring

theorem timeout_zero (P : Plan n) (h : 0 < timeoutSlope P) (r : ℝ) :
    timeoutMargin P r = 0 ↔ r = P.margin / timeoutSlope P := by
  rw [timeout_formula,sub_eq_zero,eq_div_iff h.ne',eq_comm]

/-- Binary success minus the stipulated exclusion cost, with zero
auxiliary alarm. The other free coordinate is the game alarm rate. -/
def alarmIntercept (P : Plan 3) :=
  (1-P.target 0-P.weight 1*P.target 1-(1-P.threshold))/P.weight 2

def ClosePPM (x y : ℝ) := y-0.005 < 1000000*x ∧ 1000000*x < y+0.005

def Operating (P : Plan 3) (a alarm timeout : ℝ) : Prop :=
  1-P.threshold = a ∧
  alarmIntercept P = (0.78434-a)/P.weight 2 ∧
  P.threshold = ∑ j, P.weight j * (![P.target 0,P.target 1,alarmIntercept P,0] j) ∧
  ClosePPM (alarmIntercept P) alarm ∧ 0 < timeoutSlope P ∧
  ClosePPM (P.margin / timeoutSlope P) timeout

theorem operating3 : Operating revised (1173850841/1500000000) 262.58 119.81 := by
  norm_num [Operating,ClosePPM,alarmIntercept,timeoutSlope,Plan.margin,Fin.sum_univ_succ,
    revised,A,B,C]

theorem operating8 : Operating revised8 (30289122496741/38700000000000) 378.85 119.29 := by
  norm_num [Operating,ClosePPM,alarmIntercept,timeoutSlope,Plan.margin,Fin.sum_univ_succ,
    revised8,A,B,C]

end
end Birrell.Stat
