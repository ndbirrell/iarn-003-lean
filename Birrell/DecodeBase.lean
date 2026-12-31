module

public import Birrell.MonitorFixedRanks
public import Birrell.ComparisonDecoder

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

def S (e : ℝ) := 1 + 8*e*(1-e)
def C (e : ℝ) := Real.sqrt (S e / 3)
def R (e : ℝ) := (1 + C e)/2
def spec (q a b : ℝ) : Fin 4 → ℝ :=
  ![((1-q)+a)/2,((1-q)-a)/2,(q+b)/2,(q-b)/2]
structure Ordered (q a b : ℝ) : Prop where
  q0 : 0 ≤ q
  qh : q ≤ 1/2
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  bq : b ≤ q
  ab : a+b ≤ 1-2*q

def signD (j : Fin 3) : Fin 4 → ℝ :=
  ![![1,1,-1,-1],![1,-1,1,-1],![1,-1,-1,1]] j

def bias (A : M 4 4) (j : Fin 3) := traceNorm (walsh (colOuter A A) j)

def gap (A : M 4 4) (q : ℝ) := S q - ∑ j, (bias A j)^2

def overlap (A : M 4 4) (i l : Fin 4) := 16 * Complex.normSq ((Aᴴ*A) i l)

def metric (t : Fin 4 → ℝ) (k l : Fin 4) := 2 / (t k + t l)

def chiTerm (s : Fin 4 → ℝ) (k l : Fin 4) :=
  (s k - s l)^2 / (2*(s k + s l))

end
end Birrell.Decode
