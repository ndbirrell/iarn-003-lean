module

public import Birrell.NineCorners

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}

private theorem interpolate {x y z : ℝ} (a : x ≤ y) (b : y ≤ z) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t*x+(1-t)*z=y := by
  rcases (a.trans b).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  have p := sub_pos.mpr h
  refine ⟨(z-y)/(z-x),div_nonneg (sub_nonneg.mpr b) p.le,
    (div_le_one p).mpr (by linarith),?_⟩
  field_simp
  ring

private theorem fixed (t a : ℝ) : t*a+(1-t)*a=a := by ring

theorem Play.reduce (f : Play d D m v p L) (a : 1/2 ≤ x) (b : x ≤ p) : Play d D m v x L := by
  obtain ⟨t,g,h,e⟩ := interpolate a b
  simpa only [fixed,e] using f.corners.1.blend f g h

theorem Play.raise_loss (f : Play d D m v p L) (a : L ≤ x) (b : x ≤ 1) : Play d D m v p x := by
  obtain ⟨t,g,h,e⟩ := interpolate a b
  simpa only [fixed,e] using f.blend f.corners.2.1 g h

theorem Play.raise_aux (f : Play d D m v p L) (a : v ≤ x) (b : x ≤ 1) : Play d D m x p L := by
  obtain ⟨t,g,h,e⟩ := interpolate a b
  simpa only [fixed,e] using f.blend f.corners.2.2.1 g h

theorem Play.raise_alarm (f : Play d D m v p L) (a : m ≤ x) (b : x ≤ 1) : Play d D x v p L := by
  obtain ⟨t,g,h,e⟩ := interpolate a b
  simpa only [fixed,e] using f.blend f.corners.2.2.2 g h

theorem Play.match_pair (f : Play d D m v p L) (a : p0 ≤ p) (b : L ≤ L0) :
    Play d D m v p0 L0 :=
  (f.reduce (by norm_num [p0]) a).raise_loss b (by norm_num [L0])

def ExactScore (d D : ℕ) (m v : ℝ) : Prop :=
  ∃ p L, Play d D m v p L ∧ p-L/5=T0

theorem Play.match_score (f : Play d D m v p L) (a : T0 ≤ p-L/5) (b : 0 ≤ L) :
    ExactScore d D m v :=
  ⟨T0+L/5,L,f.reduce (by unfold T0 p0 L0; linarith) (by linarith),by ring⟩

theorem ExactScore.observed (f : ExactScore d D m v) : Score d D m v := by
  obtain ⟨p,L,h,e⟩ := f
  exact score_of_play h e

theorem ExactScore.raise_aux (f : ExactScore d D m v) (a : v ≤ x) (b : x ≤ 1) :
    ExactScore d D m x := by
  obtain ⟨p,L,h,e⟩ := f
  exact ⟨p,L,h.raise_aux a b,e⟩

theorem ExactScore.blend (f : ExactScore d D m v) (g : ExactScore d D x y)
    (a : 0 ≤ t) (b : t ≤ 1) :
    ExactScore d D (t*m+(1-t)*x) (t*v+(1-t)*y) := by
  obtain ⟨p,L,h,e⟩ := f
  obtain ⟨q,N,k,r⟩ := g
  exact ⟨_,_,h.blend k a b,by linear_combination t*e+(1-t)*r⟩

end
end Birrell.Nine
