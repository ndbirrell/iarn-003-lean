module

public import Birrell.StatConcentration

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory Filter
noncomputable section

/- Outward enclosures for the endpoint log moments. The mass can
be left unnormalised, avoiding a division by the tilted normaliser
at each individual endpoint. -/

structure Box where
  lo : ℝ
  hi : ℝ
  left : ℝ
  right : ℝ

namespace Box

def Contains (b : Box) (m z : ℝ) : Prop :=
  0 ≤ b.lo ∧ b.lo ≤ m ∧ m ≤ b.hi ∧ b.left ≤ z ∧ z ≤ b.right

def small (b : Box) (l u : ℝ) := max 0 (max (b.left - u) (l - b.right))
def large (b : Box) (l u : ℝ) := max (b.right - l) (u - b.left)
def low (b : Box) := min (b.lo * b.left) (b.hi * b.left)
def high (b : Box) := max (b.lo * b.right) (b.hi * b.right)

variable {b : Box} {m z l u y : ℝ}

theorem linear {a x b : ℝ} (l : a ≤ x) (r : x ≤ b) (t : ℝ) :
    min (a*t) (b*t) ≤ x*t ∧ x*t ≤ max (a*t) (b*t) := by
  rcases le_total 0 t with p|p
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right l p),
      le_max_of_le_right (mul_le_mul_of_nonneg_right r p)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right r p),
      le_max_of_le_left (mul_le_mul_of_nonpos_right l p)⟩

theorem Contains.first (h : b.Contains m z) :
    b.low ≤ m*z ∧ m*z ≤ b.high := by
  obtain ⟨p,a,c,d,e⟩ := h
  exact ⟨(linear a c _).1.trans (mul_le_mul_of_nonneg_left d (p.trans a)),
    (mul_le_mul_of_nonneg_left e (p.trans a)).trans (linear a c _).2⟩

theorem Contains.centred (h : b.Contains m z) (hl : l ≤ y) (hu : y ≤ u) :
    b.lo * b.small l u ^ 2 ≤ m * (z-y)^2 ∧
      m * |z-y|^3 ≤ b.hi * b.large l u ^ 3 := by
  obtain ⟨p,a,c,d,e⟩ := h
  have j : b.small l u ≤ |z-y| :=
    max_le (abs_nonneg _) (max_le
      ((sub_le_sub d hu).trans (le_abs_self _))
      ((sub_le_sub hl e).trans (by rw [abs_sub_comm]; exact le_abs_self _)))
  have k : |z-y| ≤ b.large l u := by
    rw [abs_le]
    exact ⟨by have := le_max_right (b.right-l) (u-b.left); unfold large; linarith,
      (sub_le_sub e hl).trans (le_max_left _ _)⟩
  have nn : 0 ≤ b.small l u := le_max_left _ _
  constructor
  · rw [← sq_abs (z-y)]
    exact mul_le_mul a (pow_le_pow_left₀ nn j _) (sq_nonneg _) (p.trans a)
  · exact mul_le_mul c (pow_le_pow_left₀ (abs_nonneg _) k _) (by positivity)
      ((p.trans a).trans c)

end Box

variable {ι : Type} [Fintype ι] {w g : ι → ℝ} {l u v d L U β : ℝ}

def absThird (w g : ι → ℝ) := ∑ i, w i * |Real.log (g i) - meanLog w g|^3

/-- Two-sided mean, lower variance and upper third moment suffice. -/
structure Moments (w g : ι → ℝ) (l u v d : ℝ) : Prop where
  left : l ≤ meanLog w g
  right : meanLog w g ≤ u
  variance : v ≤ logVar w g
  third : absThird w g ≤ d

theorem box_moments (b : ι → Box) (pos : 0 < β) (one : ∑ i, w i = 1)
    (box : ∀ i, (b i).Contains (β*w i) (Real.log (g i)))
    (totalL : L ≤ ∑ i, (b i).lo) (totalU : ∑ i, (b i).hi ≤ U)
    (left : max (L*l) (U*l) ≤ ∑ i, (b i).low)
    (right : ∑ i, (b i).high ≤ min (L*u) (U*u))
    (var : max (L*v) (U*v) ≤ ∑ i, (b i).lo * (b i).small l u ^ 2)
    (third : ∑ i, (b i).hi * (b i).large l u ^ 3 ≤ min (L*d) (U*d)) :
    Moments w g l u v d := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (box i).2.1
  have k := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (box i).2.2.1
  rw [← Finset.mul_sum,one,mul_one] at h k
  have lb := totalL.trans h
  have ub := k.trans totalU
  have le : l ≤ meanLog w g := by
    apply le_of_mul_le_mul_left _ pos
    rw [meanLog,Finset.mul_sum]
    refine (Box.linear lb ub l).2.trans (left.trans (Finset.sum_le_sum ?_))
    intro i _
    rw [← mul_assoc]
    exact (box i).first.1
  have ge : meanLog w g ≤ u := by
    apply le_of_mul_le_mul_left _ pos
    rw [meanLog,Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum ?_) (right.trans (Box.linear lb ub u).1)
    intro i _
    rw [← mul_assoc]
    exact (box i).first.2
  refine ⟨le,ge,?_,?_⟩
  · apply le_of_mul_le_mul_left _ pos
    rw [logVar,Finset.mul_sum]
    refine (Box.linear lb ub v).2.trans (var.trans (Finset.sum_le_sum ?_))
    intro i _
    rw [← mul_assoc]
    exact ((box i).centred le ge).1
  · apply le_of_mul_le_mul_left _ pos
    rw [absThird,Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum ?_) (third.trans (Box.linear lb ub d).1)
    intro i _
    rw [← mul_assoc]
    exact ((box i).centred le ge).2

/-- Compare unnormalised tilted masses by squaring. -/
theorem Box.tilted {r : ι → ℝ} {i : ι} {b : Box}
    (pos : 0 < tiltK r g (1/2)) (hg : 0 < g i) (hr : 0 ≤ r i)
    (h : 0 ≤ b.lo ∧ 0 ≤ b.hi ∧ b.lo ^ 2 * g i ≤ (r i)^2 ∧
      (r i)^2 ≤ b.hi ^ 2 * g i)
    (logs : b.left ≤ Real.log (g i) ∧ Real.log (g i) ≤ b.right) :
    b.Contains (tiltK r g (1/2) * tilt r g (1/2) i) (Real.log (g i)) := by
  rw [Contains,tilt,mul_div_cancel₀ _ pos.ne',
    show -(1/2:ℝ) * Real.log (g i) = -(Real.log (g i)/2) by ring,
    Real.exp_neg,Real.exp_half,Real.exp_log hg,← div_eq_mul_inv]
  refine ⟨h.1,(le_div_iff₀ (Real.sqrt_pos.mpr hg)).mpr ?_,
    (div_le_iff₀ (Real.sqrt_pos.mpr hg)).mpr ?_,logs⟩
  · apply (sq_le_sq₀ (mul_nonneg h.1 (Real.sqrt_nonneg _)) hr).mp
    rw [mul_pow,Real.sq_sqrt hg.le]
    exact h.2.2.1
  · apply (sq_le_sq₀ hr (mul_nonneg h.2.1 (Real.sqrt_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt hg.le]
    exact h.2.2.2

end
end Birrell.Stat
