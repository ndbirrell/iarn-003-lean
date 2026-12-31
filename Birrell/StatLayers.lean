module

public import Birrell.CalPlan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory Filter
noncomputable section

/- A finite law, with atoms allowed. The interval error is twice
the uniform distribution function error. -/
variable {ι : Type} [Fintype ι] {w z : ι → ℝ} {ρ D : ℝ}

def IntervalBound (w z : ι → ℝ) (ρ D : ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → (∑ i, if z i ∈ Set.Icc a b then w i else 0) ≤ ρ*(b-a)+D

private def excess (f : ℝ → ℝ) (t y : ℝ) := max (f y-t) 0

private theorem excess_int {f : ℝ → ℝ}
    (hi : ∀ a b, IntervalIntegrable f volume a b) (t a b : ℝ) :
    IntervalIntegrable (excess f t) volume a b := by
  have k : IntervalIntegrable (fun y => f y-t) volume a b :=
    (hi a b).sub intervalIntegrable_const
  have p : IntervalIntegrable (fun _ => (0:ℝ)) volume a b := intervalIntegrable_const
  exact ⟨k.1.sup p.1,k.2.sup p.2⟩

private theorem strip {f : ℝ → ℝ}
    (hi : ∀ a b, IntervalIntegrable f volume a b)
    {A a b B t u : ℝ} (l : A ≤ a) (m : a ≤ b) (r : b ≤ B) (tu : t ≤ u)
    (h : ∀ y ∈ Set.Icc a b, u ≤ f y) :
    (b-a)*(u-t) ≤ (∫ y in A..B, excess f t y) - ∫ y in A..B, excess f u y := by
  let g := fun y => excess f t y - excess f u y
  have ig (x y : ℝ) : IntervalIntegrable g volume x y :=
    (excess_int hi t x y).sub (excess_int hi u x y)
  have nn (y : ℝ) : 0 ≤ g y :=
    sub_nonneg.mpr (max_le_max (sub_le_sub_left tu _) le_rfl)
  have pr := intervalIntegral.integral_mono_interval l m r
    (Eventually.of_forall nn) (ig A B)
  rw [← intervalIntegral.integral_sub (excess_int hi t A B) (excess_int hi u A B)]
  refine le_trans ?_ pr
  have c : (∫ _y in a..b, u-t) = (b-a)*(u-t) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [← c]
  refine intervalIntegral.integral_mono_on m intervalIntegrable_const (ig a b) ?_
  intro y hy
  unfold g excess
  rw [max_eq_left (sub_nonneg.mpr (tu.trans (h y hy))), max_eq_left (sub_nonneg.mpr (h y hy))]
  exact le_of_eq (by ring)

/-- Peel the lowest remaining level. Each layer pays for its width
from the area integral and for its height from the cdf error. -/
private theorem layers (nw : ∀ i, 0 ≤ w i) (hr : 0 ≤ ρ) (hd : 0 ≤ D)
    (hb : IntervalBound w z ρ D) {f : ℝ → ℝ}
    (hi : ∀ a b, IntervalIntegrable f volume a b)
    (fu : ∀ x, f x ≤ 1)
    (shape : ∀ a b y, a ≤ y → y ≤ b → min (f a) (f b) ≤ f y)
    {A B : ℝ} (ab : A ≤ B) (dom : ∀ i, z i ∈ Set.Icc A B)
    (s : Finset ι) (t : ℝ) (t1 : t ≤ 1) (ht : ∀ i ∈ s, t ≤ f (z i)) :
    ∑ i ∈ s, w i * (f (z i)-t) ≤ ρ * (∫ y in A..B, excess f t y) + D*(1-t) := by
  classical
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨i,ii,low⟩ := s.exists_min_image (fun j => f (z j)) ne
      obtain ⟨l,il,left⟩ := s.exists_min_image z ne
      obtain ⟨r,ir,right⟩ := s.exists_max_image z ne
      have a := left r ir
      have mw : ∑ j ∈ s, w j ≤ ρ*(z r-z l)+D := by
        refine le_trans ?_ (hb _ _ a)
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => nw j)
        exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,left j hj,right j hj⟩
      have sa := strip hi (dom l).1 a (dom r).2 (ht i ii)
        (fun y e => (le_min (low l il) (low r ir)).trans
          (shape _ _ _ e.1 e.2))
      have recu := ih (s.erase i) (Finset.erase_ssubset ii) _ (fu (z i))
        (fun j hj => low j (Finset.mem_of_mem_erase hj))
      have es := Finset.sum_erase_add s (fun j => w j * (f (z j)-f (z i))) ii
      simp only [sub_self,mul_zero,add_zero] at es
      rw [es] at recu
      have eq : ∑ j ∈ s, w j * (f (z j)-t) =
          ∑ j ∈ s, w j * (f (z j)-f (z i)) + (∑ j ∈ s, w j)*(f (z i)-t) := by
        rw [Finset.sum_mul,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [eq]
      linarith only [recu, mul_le_mul_of_nonneg_left sa hr,
        mul_le_mul_of_nonneg_right mw (sub_nonneg.mpr (ht i ii))]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.sum_empty]
      exact add_nonneg (mul_nonneg hr (intervalIntegral.integral_nonneg_of_forall ab
        fun _ => le_max_right _ _)) (mul_nonneg hd (sub_nonneg.mpr t1))

theorem area_bound [Nonempty ι] (nw : ∀ i, 0 ≤ w i) (hr : 0 ≤ ρ) (hd : 0 ≤ D)
    (hb : IntervalBound w z ρ D) {f : ℝ → ℝ} {area : ℝ}
    (hi : ∀ a b, IntervalIntegrable f volume a b)
    (fr : ∀ y, f y ∈ Set.Icc (0:ℝ) 1)
    (shape : ∀ a b y, a ≤ y → y ≤ b → min (f a) (f b) ≤ f y)
    (ha : ∀ a b, a ≤ b → (∫ y in a..b, f y) ≤ area) :
    ∑ i, w i * f (z i) ≤ ρ*area + D := by
  obtain ⟨l,_,left⟩ := Finset.univ.exists_min_image z Finset.univ_nonempty
  obtain ⟨r,ir,right⟩ := Finset.univ.exists_max_image z Finset.univ_nonempty
  have k := layers nw hr hd hb hi (fun y => (fr y).2) shape (left r ir)
    (fun j => ⟨left j (Finset.mem_univ _),right j (Finset.mem_univ _)⟩)
    Finset.univ 0 zero_le_one (fun i _ => (fr _).1)
  have e : excess f 0 = f := by
    funext y
    simp [excess,max_eq_left (fr y).1]
  rw [e] at k
  simp only [sub_zero,mul_one] at k
  exact k.trans (add_le_add (mul_le_mul_of_nonneg_left (ha _ _ (left r ir)) hr) le_rfl)

end
end Birrell.Stat
