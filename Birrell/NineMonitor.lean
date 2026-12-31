module

public import Birrell.NineDilute

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}

/-- Attach a common monitor to a fixed game, with exactly k sacrificed
uniform auxiliary labels. This keeps each of the two game rates. -/
theorem monitored (dim : d = D+2) {k : ℕ} (hk : k ≤ D) {ρ R : Fin 4 → M d d}
    {P : M d d} {E F : Fin 3 → M d d} (h : ∀ i, Density (ρ i)) (a : IsStarProjection P)
    (b : P.rank = 2+k) (c : ∀ j, BinaryEffects (E j) (F j)) (r : NullExclusion R)
    (i : paperCost P ρ=m) (j : paperSuccess ρ E F=p) (l : matchLoss ρ R=L) (hd : 4 ≤ d) :
    Play d D m (k/(D:ℝ)) p L := by
  let u : Fin (D+1) := ⟨k,by omega⟩
  obtain ⟨H,σ,g,w,_⟩ := pass_projector (t:=u) (by omega) (uniform_prior (by omega))
    a (by dsimp [u]; omega)
  rw [uniform_missed] at w
  exact play_of_trial ⟨ρ,E,F,R,P,H,σ,h,c,r,g,by rw [i,j,l,w]⟩

theorem plane_play (dim : d = D+2) (hd : 4 ≤ d) {ρ R : Fin 4 → M d d}
    {P : M d d} {E F : Fin 3 → M d d} (h : ∀ i, Density (ρ i)) (a : IsStarProjection P)
    (b : P.rank = 2) (c : ∀ j, BinaryEffects (E j) (F j)) (r : NullExclusion R)
    (i : paperCost P ρ=m) (j : paperSuccess ρ E F=p) (l : matchLoss ρ R=L) :
    Play d D m 0 p L := by
  simpa using monitored dim (k:=0) (by omega) h a b c r i j l hd

theorem perfect (dim : d = D+2) (hd : 4 ≤ d) : Play d D 0 (2/D) 1 0 := by
  obtain ⟨ρ,P,E,F,R,h,a,b,c,r,e⟩ := singleRank_iff.mp (four_point 1 hd)
  simp only [Prod.mk.injEq,one_mul] at e
  have u := success_le_one h c
  have l := loss_nonneg h r
  obtain ⟨x,y⟩ := e
  simpa using monitored dim (k:=2) (by omega) h a b c r x.symm
    (show paperSuccess ρ E F=1 by linarith) (show matchLoss ρ R=0 by linarith) hd

def theta (D : ℕ) (v : ℝ) : ℝ := D*v/2

theorem theta_ge (hd : 0 < D) : 2*θ/D ≤ v ↔ θ ≤ theta D v := by
  have h : (0:ℝ) < D := by exact_mod_cast hd
  rw [div_le_iff₀ h,theta]
  constructor <;> intro t <;> linarith

theorem combine (dim : d = D+2) (hd : 4 ≤ d) (a : 0 ≤ θ) (b : θ < 1)
    (h : Play d D (m/(1-θ)) 0 p L) :
    Play d D m (2*θ/D) (θ+(1-θ)*p) ((1-θ)*L) := by
  have s := (perfect dim hd).blend h a b.le
  rwa [mul_zero,zero_add,mul_div_cancel₀ _ (sub_pos.mpr b).ne',
    mul_zero,add_zero,mul_one,zero_add,← mul_div_assoc,mul_comm θ 2] at s

end
end Birrell.Nine
