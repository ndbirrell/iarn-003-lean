module

public import Birrell.FiveRank

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section


def sz (z : ℝ) := 1-(1-3*z)^2/16
def win (z : ℝ) := 1/2 + Real.sqrt (sz z/3)/2
def rad (z : ℝ) := Real.sqrt (1-z^2)
def u (z : ℝ) := Real.sqrt (1-rad z)
def lat (a : ℝ) := a * Real.sqrt (2-a^2)
def J (a : ℝ) := win (lat a)
def umax := u (1/3)
def payoff (γ z : ℝ) := win z - γ * (1-rad z)
def var3 (k : Fin 3 → ℝ) := ∑ i, (k i - (∑ j, k j)/3)^2
/-- Squared optimal qubit biases in coordinates along and across the
latitude axis. Input zero is the omitted label. -/
def key (z w : ℝ) (y : ℂ) (s : Fin 3 → ℂ) (i : Fin 3) :=
  ((w-z)^2 + Complex.normSq (2*s i + y - ∑ j, s j))/16

end
end Birrell.Lat
