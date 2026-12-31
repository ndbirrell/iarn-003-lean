module

public import Birrell.NineCycFamily

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Matrix Lat.Trine
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
local notation "Mat" => M 3 3
local notation "Ket" => Fin 3 → ℂ
set_option maxHeartbeats 850000


/-- The optimal cyclic readout can be used in every larger dimension,
with both game rates and the leakage cost preserved. -/
theorem cyclic {d : ℕ} (hd : 3 ≤ d) {e z t : ℝ} (he : 0 < e) (he' : e < 3/4)
    (hz : 0 ≤ z) (hz' : z ≤ 1/3) (hb : 1 < B e z) (ht : 0 < t) (h : eqn e z t) :
    ∃ (ρ : Fin 4 → M d d) (P : M d d) (E F : Fin 3 → M d d) (L : Fin 4 → M d d),
      (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
      (∀ j, BinaryEffects (E j) (F j)) ∧ NullExclusion L ∧ paperCost P ρ = e ∧
      paperSuccess ρ E F = 1/2+t/4 ∧ matchLoss ρ L = loss e z := by
  obtain ⟨a,p,r,k,x,y⟩ := family_data he.le he' hz hz'
  obtain ⟨E,F,b,s⟩ := (family_optimal he he' hz hz' hb ht h).1
  obtain ⟨ρ,P,U,V,L,q,g,j,o,w,hc,hl,hs⟩ := Lat.Trine.pad_game hd a p r b k
  exact ⟨ρ,P,U,V,L,q,g,j,o,w,hc.trans x,hs.trans s,hl.trans y⟩

end
end Birrell.Nine
