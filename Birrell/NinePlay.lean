module

public import Birrell.NineDefs
public import Birrell.FiveAverage

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}

abbrev Rates := ℝ × ℝ × ℝ × ℝ

/-- The same detector produces the two monitor errors. The four
coordinates keep both game rates, before selecting a penalty. -/
def trials (d D : ℕ) (ok : (Fin 4 → M d d) → Prop) : Set Rates :=
  {z | ∃ (ρ : Fin 4 → M d d) (E F : Fin 3 → M d d) (R : Fin 4 → M d d)
    (S : M d d) (H σ : Fin D → M d d),
    (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧ ok R ∧ Detector S H σ ∧
    z = (paperCost S ρ,auxError (uniform D) H σ,paperSuccess ρ E F,matchLoss ρ R)}

def Play (d D : ℕ) (m v p L : ℝ) : Prop :=
  (m,v,p,L) ∈ convexHull ℝ (trials d D NullExclusion)

theorem play_of_trial (h : (m,v,p,L) ∈ trials d D NullExclusion) : Play d D m v p L :=
  subset_convexHull ℝ _ h

theorem Play.blend (f : Play d D m v p L) (g : Play d D x y z w) (a : 0 ≤ t) (b : t ≤ 1) :
    Play d D (t*m+(1-t)*x) (t*v+(1-t)*y) (t*p+(1-t)*z) (t*L+(1-t)*w) :=
  convex_convexHull ℝ _ f g a (sub_nonneg.mpr b) (by ring)

/-- Induction on shared mixtures, retaining every rate. -/
theorem Play.build {U : ℝ → ℝ → ℝ → ℝ → Prop} (h : Play d D m v p L)
    (single : ∀ m v p L, (m,v,p,L) ∈ trials d D NullExclusion → U m v p L)
    (join : ∀ m v p L x y z w t, U m v p L → U x y z w → 0 ≤ t → t ≤ 1 →
      U (t*m+(1-t)*x) (t*v+(1-t)*y) (t*p+(1-t)*z) (t*L+(1-t)*w)) : U m v p L := by
  let K : Set Rates := {q | U q.1 q.2.1 q.2.2.1 q.2.2.2}
  have cv : Convex ℝ K := by
    rintro ⟨m,v,p,L⟩ f ⟨x,y,z,w⟩ g a b ha hb ab
    rw [show b = 1-a by linarith]
    exact join m v p L x y z w a f g ha (by linarith)
  exact convexHull_min (show trials d D NullExclusion ⊆ K from fun ⟨m,v,p,L⟩ => single m v p L) cv h

theorem Play.project (h : Play d D m v p L) (γ : ℝ) :
    (m,v,p-γ*L) ∈ observed (game d γ) (uniform D) := by
  apply Play.build (U:=fun m v p L => (m,v,p-γ*L) ∈ observed (game d γ) (uniform D)) h
  · rintro _ _ _ _ ⟨ρ,E,F,R,S,H,σ,a,b,c,f,k⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Prod.mk.inj k |>.imp_right (fun i => Prod.mk.inj i |>.imp_right Prod.mk.inj)
    exact subset_convexHull ℝ _ (trial_iff.mpr ⟨ρ,E,F,R,S,H,σ,a,b,c,f,rfl⟩)
  · intro m v p L x y z w t f g a b
    rw [show t*p+(1-t)*z-γ*(t*L+(1-t)*w) = t*(p-γ*L)+(1-t)*(z-γ*w) by ring]
    exact convex_convexHull ℝ _ f g a (sub_nonneg.mpr b) (by ring)

/-- A score-only experiment can use arbitrary simulated exclusion and
arbitrary common randomness without restricting to a particular pair. -/
def Score (d D : ℕ) (m v : ℝ) : Prop :=
  (m,v,T0) ∈ observed (game d (1/5)) (uniform D)

theorem score_of_play (h : Play d D m v p L) (e : p-L/5=T0) : Score d D m v := by
  have f := h.project (1/5)
  rwa [show p-1/5*L=T0 by linarith] at f

end
end Birrell.Nine
