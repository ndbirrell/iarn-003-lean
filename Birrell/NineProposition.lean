module

public import Birrell.NineWindows
public import Birrell.NineAverage
public import Birrell.NineUpRounded

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}

/-- Paper 2, Proposition 9. The score alone is reproducible at
the exact alarm and auxiliary errors, but the joint rates are not. -/
theorem proposition9 (dim : d = D+2) (hd : 4 ≤ d)
    (lo : 0 ≤ m) (hi : m ≤ 0.0005)
    (a : 0.00680-13.6*m ≤ (D:ℝ)*v/2) (b : (D:ℝ)*v/2 ≤ 0.00682-13.6*m) :
    (m,v,0.78514) ∈ observed (game d (1/5)) (uniform D) ∧
      ¬Play d D m v 0.78594 0.004 := by
  have f := strip_lower dim hd lo hi a b
  have r := (strip_upper (fun _ h => strip_line h) hi).reject dim hd b
  have t : (0.78514:ℝ) = T0 := by norm_num [T0,p0,L0]
  rw [t]
  exact ⟨f.observed,r⟩

/-- The band gives a lower bound on the supremum. The zero-error
construction at 660 per million gives the opposite bound. -/
theorem alarm_supremum (dim : d = D+2) (hd : 4 ≤ d) :
    0.0005 ≤ sSup (alarms d D) ∧ sSup (alarms d D) ≤ 0.00066 := by
  apply separation_limit dim hd
  exact (proposition9 (v:=0) dim hd (by norm_num) le_rfl
    (by norm_num) (by norm_num)).2

theorem strip_test (dim : d = D+2) (hd : 4 ≤ d) (h : Play d D m v p L0) :
    p ≤ 0.782914+2.954*m+0.217086*theta D v+0.386*L0 := by
  have z := h.line dim hd (by norm_num : (0:ℝ)<0.386)
    (by norm_num : (0.782914:ℝ)<1) (by norm_num : (19:ℝ)/20 ≤ 2.954)
    (strip_line (by omega))
  linarith only [z]

end
end Birrell.Nine
