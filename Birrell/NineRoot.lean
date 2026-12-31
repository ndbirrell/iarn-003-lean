module

public import Birrell.NineDefs

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {e z l r : ℝ}

private theorem coeff (he : 0 < e) (he' : e < 3/4) (hz : 0 ≤ z) :
    0 < A e z ∧ 0 < C e := by
  have h : 0 < 3-C e := by unfold C; linarith
  exact ⟨by unfold A; positivity,by unfold C; positivity⟩

private theorem cross (he : 0 < e) (he' : e < 3/4) (hz : 0 ≤ z) (hb : 1 < B e z)
    (hl : 0 ≤ l) (hr : l < r) (lo : 1 < lhs e z l) (hi : lhs e z r < 1) :
    ∃ t, l < t ∧ t < r ∧ eqn e z t := by
  obtain ⟨a,c⟩ := coeff he he' hz
  have b := sub_pos.mpr hb
  have ct : ContinuousOn (lhs e z) (Set.Icc l r) := by
    unfold lhs
    refine continuousOn_const.mul ((ContinuousOn.add ?_ ?_).add ?_)
    all_goals
      apply ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
      intro x hx
      have xp := hl.trans hx.1
      dsimp
      positivity
  obtain ⟨x,hx,f⟩ := intermediate_value_Icc' hr.le ct
    (show (1:ℝ) ∈ Set.Icc (lhs e z r) (lhs e z l) from ⟨hi.le,lo.le⟩)
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_,f⟩
  · intro h; rw [← h] at f; exact lo.ne' f
  · intro h; rw [h] at f; exact hi.ne f

theorem bracket (he : 0 < e) (he' : e < 3/4) (hz : 0 ≤ z) (_hz' : z ≤ 1/3)
    (hb : 1 < B e z) (hl : 0 < l) (hr : l < r) (lo : 1 < lhs e z l) (hi : lhs e z r < 1) :
    ∃ t, l < t ∧ t < r ∧ eqn e z t :=
  cross he he' hz hb hl.le hr lo hi

theorem decreasing (he : 0 < e) (he' : e < 3/4) (hz : 0 ≤ z) (hb : 1 < B e z) :
    StrictAntiOn (lhs e z) (Set.Ici 0) := by
  obtain ⟨a,c⟩ := coeff he he' hz
  have b := sub_pos.mpr hb
  have p := zero_lt_one.trans hb
  intro x hx y _ h
  change 0 ≤ x at hx
  unfold lhs
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  refine add_lt_add (add_lt_add ?_ ?_) ?_
  all_goals exact div_lt_div_of_pos_left (by positivity) (by positivity) (add_lt_add_right h _)

theorem unique_root (he : 0 < e) (he' : e < 3/4) (hz : 0 ≤ z) (hb : 1 < B e z) :
    ∃! t, 0 < t ∧ eqn e z t := by
  obtain ⟨a,c⟩ := coeff he he' hz
  have b := sub_pos.mpr hb
  have p := zero_lt_one.trans hb
  have lo : 1 < lhs e z 0 := by
    simp only [lhs,add_zero,div_self a.ne',div_self c.ne']
    linarith [div_pos p b]
  have hi : lhs e z 3 < 1 := by
    have aux {u v : ℝ} (h : 0 < u) (g : 0 < v) : u/(v+3) < u/3 :=
      div_lt_div_of_pos_left h (by norm_num) (by linarith)
    unfold lhs
    have f : A e z + B e z + C e = 3 := by unfold B; ring
    linarith [aux a a,aux p b,aux c c]
  obtain ⟨t,h,_,f⟩ := cross he he' hz hb le_rfl (by norm_num) lo hi
  refine ⟨t,⟨h,f⟩,?_⟩
  rintro v ⟨hv,hv'⟩
  apply (decreasing he he' hz hb).injOn hv.le h.le
  exact Eq.trans hv' (Eq.symm f)

end
end Birrell.Nine
