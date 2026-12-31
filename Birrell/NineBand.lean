module

public import Birrell.NineConstruct
public import Birrell.NineOrigin

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}

theorem lower_edge (dim : d = D+2) (hd : 4 ≤ d) (lo : 0 ≤ m) (hi : m ≤ 0.0005) :
    ExactScore d D m (2*(0.00680-13.6*m)/D) := by
  have h := (score_endpoint dim hd).blend (score_origin dim hd) (t:=2000*m)
    (by linarith) (by linarith)
  rwa [show 2000*m*0.0005+(1-2000*m)*0=m by ring,
    show 2000*m*0+(1-2000*m)*(2*0.00680/D)=2*(0.00680-13.6*m)/D by ring] at h

theorem strip_lower (dim : d = D+2) (hd : 4 ≤ d) (lo : 0 ≤ m) (hi : m ≤ 0.0005)
    (a : 0.00680-13.6*m ≤ theta D v) (b : theta D v ≤ 0.00682-13.6*m) :
    ExactScore d D m v := by
  have g : (2:ℝ) ≤ D := by exact_mod_cast (by omega : 2 ≤ D)
  apply (lower_edge dim hd lo hi).raise_aux ((theta_ge (by omega)).mpr a)
  unfold theta at b
  by_contra! h
  nlinarith

/-- A table row gives all sufficient lower thresholds, including
the limiting case of matching the pair at zero auxiliary error. -/
theorem table_score (dim : d = D+2) (hd : 4 ≤ d) (h : ScoreCert m θ z)
    (a : 0 ≤ θ) (b : θ < 1) (c : θ ≤ theta D v) (e : v ≤ 1) : Score d D m v :=
  ((h.realize dim hd a b).raise_aux ((theta_ge (by omega)).mpr c) e).observed

theorem table_pair (dim : d = D+2) (hd : 4 ≤ d) (h : PairCert m θ z)
    (a : 0 ≤ θ) (b : θ < 1) (c : θ ≤ theta D v) (e : v ≤ 1) : Play d D m v p0 L0 :=
  (h.realize dim hd a b).raise_aux ((theta_ge (by omega)).mpr c) e

end
end Birrell.Nine
