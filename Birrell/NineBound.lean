module

public import Birrell.NineMonitor
public import Birrell.NineUpWindow

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}

/-- A linear test of two observed rates. The pricing theorem is
applied to the score for the new penalty on the same strategy. -/
theorem Play.line (dim : d = D+2) (hd : 4 ≤ d) (f : Play d D m v p L)
    {a b : ℝ} (hg : 0 < γ) (ha : a < 1) (hb : 19/20 ≤ b)
    (h : PlaneLine d γ a b) :
    p ≤ a+b*m+(1-a)*theta D v+γ*L := by
  have t : p-γ*L ≤ a+b*m+(1-a)*D/2*v :=
    uniform_many dim hd hg.le ha hb h _ (f.project γ)
  unfold theta
  linarith only [t]

theorem Exclusion.reject (dim : d = D+2) (hd : 4 ≤ d) (h : Exclusion m θ)
    (w : theta D v ≤ θ) : ¬Play d D m v p0 L0 := by
  rintro f
  obtain ⟨g,a,b,hg,ha,hb,l,j⟩ := h
  have r := f.line dim hd hg ha hb (l d (by omega))
  linarith only [j,r,mul_le_mul_of_nonneg_left w (sub_nonneg.mpr ha.le)]

theorem strip_numeric :
    0.782914+2.954*(0:ℝ)+0.217086*0.00682+0.386*L0=0.78593852652 ∧
    0.782914+2.954*0.0005+0.217086*(0.00682-13.6*0.0005)+0.386*L0=0.78593934172 ∧
    (0.78593852652:ℝ) < 0.78593934172 ∧ 0.78593934172 < p0 := by
  norm_num [L0,p0]

theorem strip_upper (h : ∀ d : ℕ, 2 ≤ d → PlaneLine d 0.386 0.782914 2.954)
    (hm : m ≤ 0.0005) : Exclusion m (0.00682-13.6*m) := by
  refine ⟨0.386,0.782914,2.954,by norm_num,by norm_num,by norm_num,h,?_⟩
  unfold p0 L0
  linarith

end
end Birrell.Nine
