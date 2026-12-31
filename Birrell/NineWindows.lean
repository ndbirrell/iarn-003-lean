module

public import Birrell.NineBound
public import Birrell.NineBand

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}

/-- Exact sufficient thresholds for one row. The upper test excludes
the pair throughout its column, including the endpoint. -/
def Window (m s u r : ℝ) : Prop :=
  ∀ {d D : ℕ} {v : ℝ}, d = D+2 → 4 ≤ d →
    (s ≤ theta D v → v ≤ 1 → Score d D m v) ∧
    (theta D v ≤ u → ¬ Play d D m v p0 L0) ∧
    (r ≤ theta D v → v ≤ 1 → Play d D m v p0 L0)

theorem window_of_checks {s u r : ℝ} (l : ScoreCert m s x) (h : Exclusion m u)
    (k : PairCert m r y) (a : 0 ≤ s) (b : s < 1) (c : 0 ≤ r) (f : r < 1) :
    Window m s u r := by
  intro d D v dim hd
  exact ⟨table_score dim hd l a b, h.reject dim hd, table_pair dim hd k c f⟩

def alarms (d D : ℕ) : Set ℝ :=
  {m | 0 ≤ m ∧ m ≤ 1 ∧ ∃ v, 0 ≤ v ∧ v ≤ 1 ∧ Score d D m v ∧ ¬ Play d D m v p0 L0}

theorem separation_limit (dim : d = D+2) (hd : 4 ≤ d)
    (a : ¬ Play d D 0.0005 0 p0 L0) :
    0.0005 ≤ sSup (alarms d D) ∧ sSup (alarms d D) ≤ 0.00066 := by
  have e : (0.0005 : ℝ) ∈ alarms d D :=
    ⟨by norm_num,by norm_num,0,le_rfl,zero_le_one,(score_endpoint dim hd).observed,a⟩
  have h : (0.00066 : ℝ) ∈ upperBounds (alarms d D) := by
    rintro m ⟨_,b,v,c,f,_,k⟩
    exact le_of_not_ge (fun l => k (above660 dim hd l b c f))
  exact ⟨le_csSup ⟨_,h⟩ e,csSup_le ⟨_,e⟩ h⟩

theorem zero_row (dim : d = D+2) (hd : 4 ≤ d) (a : 0 ≤ v) (b : v ≤ 1) :
    Score d D 0.00066 v ∧ Play d D 0.00066 v p0 L0 := by
  have w := above660 dim hd le_rfl (by norm_num) a b
  exact ⟨score_of_play w rfl,w⟩

end
end Birrell.Nine
