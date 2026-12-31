module

public import Birrell.SixCommon
public import Mathlib.Analysis.Convex.Function

@[expose] public section
set_option autoImplicit false
namespace Birrell.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {a p q V : ℝ} {f : ℝ → ℝ}

/-- Interpolate the rank-two and perfect-play points without using rank
three. After the second point, unused auxiliary budget is allowed. -/
def skipValue (a p q V : ℝ) := blend a 1 (min 1 (V/(p+q)))

/-- Explicit form of the upper envelope, with a separate middle vertex
only when the first segment would have the greater slope. -/
def hullValue (a p q V : ℝ) :=
  if p+q ≤ V then 1
  else if p/8 < (7/8-a)*q then
    if V ≤ p then blend a (7/8) (V/p) else blend (7/8) 1 ((V-p)/q)
  else blend a 1 (V/(p+q))

/-- A concave majorant of the three points with the prescribed constant
extension to the right. The endpoint bound forces the intervening tail. -/
def Covers (a p q : ℝ) (f : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Set.Icc (0:ℝ) 1) f ∧ a ≤ f 0 ∧ 7/8 ≤ f p ∧ 1 ≤ f (p+q) ∧ 1 ≤ f 1

def LeastEnvelope (a p q : ℝ) (f : ℝ → ℝ) : Prop :=
  Covers a p q f ∧ ∀ g, Covers a p q g → ∀ V ∈ Set.Icc (0:ℝ) 1, f V ≤ g V

theorem chord_lower (hc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) f)
    {x y u v t : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hu : u ≤ f x) (hv : v ≤ f y) (lo : 0 ≤ t) (hi : t ≤ 1)
    (e : blend x y t = V) : blend u v t ≤ f V := by
  rw [← e]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hi))
    (mul_le_mul_of_nonneg_left hv lo)).trans (hc.2 hx hy (sub_nonneg.mpr hi) lo (by ring))

/-- Every concave majorant is at least the displayed interpolation.
This also treats p+q=1 where the constant tail is a single point. -/
theorem hull_le_cover (hp : 0 < p) (hq : 0 < q) (hs : p+q ≤ 1)
    (h : Covers a p q f) (hv : V ∈ Set.Icc (0:ℝ) 1) : hullValue a p q V ≤ f V := by
  obtain ⟨hc,hu,hm,hw,ht⟩ := h
  have v := hv.1
  have w := hv.2
  have o : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have m : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le,by linarith⟩
  have s : p+q ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,hs⟩
  unfold hullValue
  split
  next l =>
    rcases hs.eq_or_lt with e|e
    · rw [le_antisymm w (by linarith)]; exact ht
    have d := sub_pos.mpr e
    have r := chord_lower (V := V) hc s ⟨zero_le_one,le_rfl⟩ hw ht
      (t := (V-(p+q))/(1-(p+q))) (div_nonneg (sub_nonneg.mpr l) d.le)
      ((div_le_one d).mpr (by linarith)) (by unfold blend; field_simp; ring)
    rwa [show ∀ t, blend 1 1 t = 1 from fun t => by unfold blend; ring] at r
  next l =>
    split
    · split
      next e =>
        exact chord_lower hc o m hu hm (by positivity) ((div_le_one hp).mpr e)
          (by unfold blend; field_simp; ring)
      next e =>
        exact chord_lower hc m s hm hw (div_nonneg (by linarith) hq.le)
          ((div_le_one hq).mpr (by linarith)) (by unfold blend; field_simp; ring)
    · exact chord_lower hc o s hu hw (by positivity)
        ((div_le_one (add_pos hp hq)).mpr (by linarith)) (by unfold blend; field_simp; ring)

theorem middle_above (hp : 0 < p) (hq : 0 < q) :
    skipValue a p q p < 7/8 ↔ p/8 < (7/8-a)*q := by
  rw [skipValue,min_eq_right ((div_le_one (add_pos hp hq)).mpr (by linarith)),blend]
  have d := add_pos hp hq
  rw [← mul_lt_mul_iff_right₀ d]
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem rare_ratio (hp : 0 < p) (ha : a < 7/8) :
    p/8 < (7/8-a)*q ↔ (1/8)/(7/8-a) < q/p := by
  rw [div_lt_div_iff₀ (sub_pos.mpr ha) hp]
  constructor <;> intro h <;> linarith only [h]

theorem skip_when_flat (hp : 0 < p) (hq : 0 < q) (le : (7/8-a)*q ≤ p/8) (V : ℝ) :
    hullValue a p q V = skipValue a p q V := by
  have d := add_pos hp hq
  rw [hullValue,ite_eq_right (not_lt.mpr le),skipValue]
  split
  next h => rw [min_eq_left ((one_le_div d).mpr h)]; simp [blend]
  next h => rw [min_eq_right ((div_le_one d).mpr (by linarith))]

end
end Birrell.Six
