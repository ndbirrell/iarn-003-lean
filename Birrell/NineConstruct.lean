module

public import Birrell.NineMonitor
public import Birrell.NineCyclic
public import Birrell.NineNumbers

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}

/-- Each input to the scalar checks is implemented by a monitored
three-outcome game in the requested dimension. -/
theorem Data.realize (dim : d = D+2) (hd : 4 ≤ d) (a : 0 ≤ θ) (b : θ < 1)
    (h : Data m θ z t) : Play d D m (2*θ/D) (mixP θ t) (mixL m θ z) := by
  obtain ⟨e,f,g,i,k,l,n⟩ := h
  obtain ⟨ρ,P,E,F,R,q,r,s,u,w,c,j,v⟩ := cyclic (d:=d) (by omega) e f g i k l n
  exact combine dim hd a b (plane_play dim hd q r s u w c j v)

theorem ScoreCert.realize (dim : d = D+2) (hd : 4 ≤ d) (a : 0 ≤ θ) (b : θ < 1)
    (h : ScoreCert m θ z) : ExactScore d D m (2*θ/D) := by
  obtain ⟨t,r,j⟩ := h
  apply (r.realize dim hd a b).match_score j.le
  unfold mixL loss
  have := sub_pos.mpr b
  positivity

theorem PairCert.realize (dim : d = D+2) (hd : 4 ≤ d) (a : 0 ≤ θ) (b : θ < 1)
    (h : PairCert m θ z) : Play d D m (2*θ/D) p0 L0 := by
  obtain ⟨t,r,i,j⟩ := h
  exact (r.realize dim hd a b).match_pair i.le j.le

theorem row660 (dim : d = D+2) (hd : 4 ≤ d) :
    Play d D 0.00066 0 p0 L0 := by
  simpa using pair660.realize dim hd le_rfl zero_lt_one

theorem above660 (dim : d = D+2) (hd : 4 ≤ d) (a : 0.00066 ≤ m) (b : m ≤ 1)
    (c : 0 ≤ v) (e : v ≤ 1) : Play d D m v p0 L0 :=
  ((row660 dim hd).raise_alarm a b).raise_aux c e

theorem score_endpoint (dim : d = D+2) (hd : 4 ≤ d) :
    ExactScore d D 0.0005 0 := by
  simpa using score500.realize dim hd le_rfl zero_lt_one

end
end Birrell.Nine
