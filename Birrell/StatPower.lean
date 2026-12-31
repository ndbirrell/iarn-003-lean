module

public import Birrell.CalPlan

@[expose] public section
set_option autoImplicit false

namespace Birrell.Stat
open Cal
noncomputable section

variable {n : ℕ} (P : Plan n)

abbrev Endpoint (n : ℕ) := Fin (n+1) × Bool

def endpointMass (i : Endpoint n) : ℝ :=
  P.freq i.1 * (if i.2 then P.target i.1 else 1 - P.target i.1)

def endpointG (i : Endpoint n) : ℝ :=
  P.G i.1 (if i.2 then 1 else 0)

def major (α p : ℝ) : ℝ := max 0 ((3 - α*p)/2)

end
end Birrell.Stat
