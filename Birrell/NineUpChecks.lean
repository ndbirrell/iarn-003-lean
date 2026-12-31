module

public import Birrell.NineUpEval

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Lat Five Box
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096


/-- Exact recipe with all global validity checks, before upward rounding. -/
structure Checked (γ a h : ℝ) : Prop where
  penalty : 0 < γ
  lower : 0 < a
  upper : a < umax
  stepPos : 0 < h
  cap : ia γ a h < 1
  price : 13/8 ≤ ib a h
  join : 1/2+Real.sqrt 3/6+(1/2+Real.sqrt 3/2)*(1/200) ≤ ia γ a h + ib a h*(1/200)
  tail : 1/2+Real.sqrt 3/2 ≤ ib a h

variable {d : ℕ} {γ x y a b : ℝ} {g u h v w : Band}

theorem Checked.line (p : Checked γ x y) (hd : 2 ≤ d) :
    PlaneLine d γ (ia γ x y) (ib x y) :=
  global_line hd p.penalty p.lower p.upper p.stepPos p.join p.tail

theorem checked_of_box (pg : Holds g γ) (pu : Holds u x) (ph : Holds h y)
    (ok : checks g u h) : Checked γ x y := by
  have e : ((((posB g ∧ posB u) ∧ test u umaxB) ∧ posB h) ∧
      test (ab g u h) (int 1)) ∧ test (pt 1625000000000000) (bb u h) ∧
      test (pt 795510000000000) (joinB (ab g u h) (bb u h)) := by
    unfold checks at ok
    simp only [Bool.and_eq_true] at ok
    exact ⟨ok.1.1,ok.1.2,ok.2⟩
  obtain ⟨⟨⟨⟨⟨f,k⟩,l⟩,m⟩,n⟩,o,r⟩ := e
  have j : 13/8 < ib x y := Box.lt (exactPoint _ (by norm_num [K])) (hb pu ph) o
  have s : Real.sqrt 3 < 1.73206 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  refine ⟨Box.gt pg f,Box.gt pu k,Box.lt pu hu l,Box.gt ph m,
    Box.lt (ha pg pu ph) h1 n,j.le,?_,by linarith⟩
  have bnd : 0.79551 < ia γ x y + ib x y * (1/200) :=
    Box.lt (exactPoint _ (by norm_num [K]))
      (plus (ha pg pu ph) (times (hb pu ph) (exactPoint _ (by norm_num [K])))) r
  linarith

def rounded (g u h v w : Band) :=
  checks g u h && test (ab g u h) v && test (bb u h) w

def Rounds (γ x y a b : ℝ) :=
  Checked γ x y ∧ ia γ x y < a ∧ ib x y < b

theorem rounds_of_box (pg : Holds g γ) (pu : Holds u x) (ph : Holds h y)
    (pv : Holds v a) (pw : Holds w b) (ok : rounded g u h v w) :
    Rounds γ x y a b := by
  unfold rounded at ok
  simp only [Bool.and_eq_true] at ok
  exact ⟨checked_of_box pg pu ph ok.1.1,Box.lt (ha pg pu ph) pv ok.1.2,Box.lt (hb pu ph) pw ok.2⟩

theorem Rounds.line (p : Rounds γ x y a b) (hd : 2 ≤ d) : PlaneLine d γ a b :=
  fun z hz => (p.1.line hd z hz).trans
    (add_le_add p.2.1.le (mul_le_mul_of_nonneg_right p.2.2.le hz.1))

theorem Rounds.check (p : Rounds γ x y a b) :
    1/2+Real.sqrt 3/6+(1/2+Real.sqrt 3/2)*(1/200) ≤ a + b*(1/200) ∧
    1/2+Real.sqrt 3/2 ≤ b ∧ 13/8 ≤ b :=
  ⟨p.1.join.trans (add_le_add p.2.1.le (mul_le_mul_of_nonneg_right p.2.2.le (by norm_num))),
   p.1.tail.trans p.2.2.le,p.1.price.trans p.2.2.le⟩

theorem coefficient_mono {θ m a' b' : ℝ} (ht : θ ≤ 1) (hm : 0 ≤ m)
    (ha : a ≤ a') (hb : b ≤ b') :
    θ + (1-θ)*a + b*m ≤ θ + (1-θ)*a' + b'*m :=
  add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht)))
    (mul_le_mul_of_nonneg_right hb hm)

end
end Birrell.Nine
