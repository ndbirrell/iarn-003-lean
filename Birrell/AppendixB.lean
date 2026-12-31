module

public import Birrell.Fit
public import Birrell.Transport
public import Birrell.Examples

/-! Finite mixtures of adapted tuples.
A reduction from a general strategy must preserve or increase the score
and preserve or decrease the population cost. No per-letter cap is used. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

structure Adapted where
  U : M 3 4
  b : M 1 4
  norm : UnitColumns U b
  cross : U * bᴴ = 0
  readout : Readout

def Adapted.p (a : Adapted) := score a.U a.b a.readout.obs
def Adapted.q (a : Adapted) := cost a.b

/-- Existential reduction target. The component costs are unrestricted.
The existence of this representation for a general strategy is a separate task. -/
def Reduced (p q : ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (a : Fin n → Adapted),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    p ≤ (∑ i, w i * (a i).p) ∧ (∑ i, w i * (a i).q) ≤ q

theorem affine_transfer {p q a b : ℝ} (m : Reduced p q) (hb : 0 ≤ b)
    (h : ∀ t : Adapted, t.p ≤ a+b*t.q) : p ≤ a+b*q := by
  obtain ⟨n,w,t,hw,ht,hp,hq⟩ := m
  exact hp.trans ((average w (fun i => (t i).p) (fun i => (t i).q)
    hw ht a b (fun i => h (t i))).trans (by gcongr))

theorem adapted_shallow (t : Adapted) :
    t.p ≤ 895775/1000000 + 19/20*t.q ∧ t.p ≤ 88975/100000 + 9/8*t.q ∧
    t.p ≤ 88975/100000 + 13/8*t.q :=
  matrix_lines t.norm t.cross t.readout

/-- Independent of the sharp qutrit estimate. -/
theorem reduced_shallow {p q : ℝ} (m : Reduced p q) :
    p ≤ 895775/1000000 + 19/20*q ∧ p ≤ 88975/100000 + 9/8*q ∧
    p ≤ 88975/100000 + 13/8*q :=
  ⟨affine_transfer m (by norm_num) (fun t => (adapted_shallow t).1),
   affine_transfer m (by norm_num) (fun t => (adapted_shallow t).2.1),
   affine_transfer m (by norm_num) (fun t => (adapted_shallow t).2.2)⟩

/-- Theorem 3 enters only in the last line. -/
theorem reduced_B1 {p q : ℝ} (h3 : QutritCeiling) (m : Reduced p q) : Lines p q :=
  ⟨(reduced_shallow m).1,(reduced_shallow m).2.1,
    affine_transfer m (by norm_num) (fun t => (pure_fit h3 t.norm t.cross t.readout).2.2)⟩

theorem improved_price {p q : ℝ} (h3 : QutritCeiling) (m : Reduced p q) :
    p ≤ 888238/1000000 + 13/8*q := interpolate (reduced_B1 h3 m)

end
end Birrell
