module

public import Birrell.EightStrict
public import Birrell.EightEquality

@[expose] public section
set_option autoImplicit false
namespace Birrell.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {γ a b M V θ y : ℝ} {w x : Fin (D+1) → ℝ}

/-- The plane support is non-strict, but rank three is strictly below
its allotted value. At zero alarms this is needed only at x = 0. -/
def Separated (d : ℕ) (γ a b x : ℝ) : Prop :=
  Phi (game d γ) 2 x ≤ a+b*x ∧ Phi (game d γ) 3 x < (1+a)/2+b*x

theorem separated_zero (hd : 4 ≤ d) (hg : 0 ≤ γ) :
    Separated d γ (Phi (game d γ) 2 0) 0 0 := by
  have h := (zero_plane_bounds (d := d) (by omega) hg).1
  obtain ⟨q,hq,hc⟩ := (rank_maximum (game d γ) (k := 3) (by decide)
    (by omega) (x := 0) le_rfl).1
  have eq : q = 0 := le_antisymm hc (rank_cost hq).1
  have u : Phi (game d γ) 3 0 ≤ 7/8 := three_zero_bound hg (by omega) hq eq
  exact ⟨by simp,by linarith only [h,u]⟩

theorem separated_term (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 ≤ γ)
    (ha : a < 1) (hb : 0 ≤ b) (i : Fin (D+1))
    {u : ℝ} (hu : 0 ≤ u) (h : Separated d γ a b u) :
    let s := Phi (game d γ) (d-D+i.val) u
    let r := a+b*u+(1-a)*D/2*missed (uniform D) i
    s ≤ r ∧ (s = r → i.val = 0 ∨ i.val = 2) := by
  have nd : (D:ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have e : (1-a)*D/2*missed (uniform D) i = (1-a)*i.val/2 := by
    rw [uniform_missed]
    field_simp
  dsimp only
  rw [e,show d-D=2 by omega]
  by_cases z : i.val=0
  · rw [z,Nat.add_zero,Nat.cast_zero,mul_zero,zero_div,add_zero]
    exact ⟨h.1,fun _ => Or.inl rfl⟩
  by_cases o : i.val=1
  · rw [o,Nat.cast_one,mul_one]
    have lt : Phi (game d γ) 3 u < a+b*u+(1-a)/2 := by linarith only [h.2]
    exact ⟨lt.le,fun eq => False.elim (lt.ne eq)⟩
  have t : (2:ℝ) ≤ i.val := by exact_mod_cast (by omega : 2 ≤ i.val)
  have cap := phi_le_one (d := d) (k := 2+i.val) hg (by omega) (by omega) hu
  have nb := mul_nonneg hb hu
  have pa := sub_pos.mpr ha
  constructor
  · linarith only [cap,nb,mul_le_mul_of_nonneg_left t pa.le]
  · intro eq
    right
    by_contra n
    have lt : (2:ℝ) < i.val := by exact_mod_cast (by omega : 2 < i.val)
    linarith only [cap,nb,eq,mul_lt_mul_of_pos_left lt pa]

/-- Uniqueness concerns the rank weights in the envelope of Theorem 1.
It imposes no uniqueness requirement on the preparations or readouts. -/
def Weights24 (w : Fin (D+1) → ℝ) (θ : ℝ) : Prop :=
  w 0 = 1-θ ∧ (∀ t, t.val = 2 → w t = θ) ∧
    (∀ t, t.val ≠ 0 → t.val ≠ 2 → w t = 0)

theorem weights_of_separation (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 ≤ γ)
    (ha : a < 1) (hb : 0 ≤ b) (htv : θ = D*V/2)
    (had : Admissible (uniform D) M V w x)
    (h : ∀ i, 0 < w i → Separated d γ a b (x i))
    (hs : (∑ i, w i*Phi (game d γ) (d-D+i.val) (x i)) =
      a+b*M+(1-a)*D/2*V) : Weights24 w θ := by
  have nd : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hc : 0 < (1-a)*D/2 := by have := sub_pos.mpr ha; positivity
  have step (i) (l : 0 < w i) :=
    separated_term dim hd hg ha hb i (had.2.1 i).1 (h i l)
  obtain ⟨hv,active⟩ := equality_terms had hb hc
    (a := a) (f := fun i => Phi (game d γ) (d-D+i.val) (x i))
    (fun i l => (step i l).1) hs
  exact weights_fixed (by omega) had.1 htv hv fun i l => (step i l).2 (active i l)

end
end Birrell.Eight
