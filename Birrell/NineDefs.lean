module

public import Birrell.LatResults

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

def p0 : ℝ := 0.78594
def L0 : ℝ := 0.004
def T0 : ℝ := p0 - L0/5

def C (e : ℝ) := 4*e
def A (e z : ℝ) := (3-C e)*(1+z)/2
def B (e z : ℝ) := 3-C e-A e z
def loss (e z : ℝ) := (Real.sqrt (A e z) - Real.sqrt (B e z) - Real.sqrt (C e))^2/3
def lhs (e z t : ℝ) := 2/3*(A e z/(A e z+t) + B e z/(B e z-1+t) + C e/(C e+t))
def eqn (e z t : ℝ) : Prop := lhs e z t = 1
def mixP (θ t : ℝ) := θ + (1-θ)*(1/2+t/4)
def mixL (m θ z : ℝ) := (1-θ)*loss (m/(1-θ)) z

def Data (m θ z t : ℝ) : Prop :=
  0 < m/(1-θ) ∧ m/(1-θ) < 3/4 ∧ 0 ≤ z ∧ z ≤ 1/3 ∧ 1 < B (m/(1-θ)) z ∧
  0 < t ∧ eqn (m/(1-θ)) z t
def ScoreCert (m θ z : ℝ) : Prop :=
  ∃ t : ℝ, Data m θ z t ∧ T0 < mixP θ t - mixL m θ z/5
def PairCert (m θ z : ℝ) : Prop :=
  ∃ t : ℝ, Data m θ z t ∧ p0 < mixP θ t ∧ mixL m θ z < L0

end
end Birrell.Nine
