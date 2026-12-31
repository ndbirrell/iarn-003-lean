module

public import Birrell.NineUpChecks

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Lat Five Box
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096


/-- The exact choices in the exclusion column. -/
def eRate (m θ : ℝ) := m / (1-θ)
def ell (θ : ℝ) := Real.sqrt (L0 / (1-θ))
def tilt (m θ : ℝ) := ell θ + eRate m θ / 2 + 2 * Real.sqrt (eRate m θ / 3)
def pen (m θ : ℝ) := slope (tilt m θ) / (2*ell θ)
def pUpper (m θ : ℝ) := θ + (1-θ)*(J (tilt m θ) + 1.52*eRate m θ)

variable {m θ : ℝ}

private theorem cancel {g f h k : ℝ} (_hg : g ≠ 0) (_hf : f ≠ 0) (hh : h ≠ 0)
    (hk : k ≠ 0) (t j : ℝ) :
    let a := j - g*(f+h^2/2+2*(h/k)) + g^2/(4*(g/(2*f))) + g*h/k
    let b := 1.52 + g/2 + g/(h*k)
    a+b*((1-t)*h^2)+(1-a)*t+g/(2*f)*((1-t)*f^2) = t+(1-t)*(j+1.52*h^2) := by
  dsimp only
  field_simp
  ring

/-- The two-rate formula follows at the chosen slope and penalty. -/
theorem two_rates (hm : 0 < m) (ht : θ < 1) (hp : 0 < pen m θ) :
    let s := tilt m θ
    let h := Real.sqrt (eRate m θ)
    let γ := pen m θ
    ia γ s h + ib s h*m + (1-ia γ s h)*θ + γ*L0 = pUpper m θ := by
  have pos := sub_pos.mpr ht
  have ef : 0 < ell θ := by unfold ell L0; positivity
  have eg : slope (tilt m θ) ≠ 0 := by
    intro e
    simp [pen,e] at hp
  have ey : 0 < eRate m θ := by unfold eRate; positivity
  have id := cancel eg ef.ne' (Real.sqrt_pos.mpr ey).ne'
    (by positivity : Real.sqrt 3 ≠ 0) θ (J (tilt m θ))
  have i : (1-θ)* (L0/(1-θ)) = L0 := by field_simp
  have q : (1-θ) * eRate m θ = m := by unfold eRate; field_simp
  have l : (1-θ)*ell θ ^ 2 = L0 := by
    rw [ell,Real.sq_sqrt (by unfold L0; positivity)]
    exact i
  have f : ell θ + eRate m θ/2 + 2*(Real.sqrt (eRate m θ)/Real.sqrt 3) = tilt m θ := by
    rw [tilt,Real.sqrt_div ey.le]
  dsimp only at id
  rw [Real.sq_sqrt ey.le,q,l,f] at id
  exact id

def Exclusion (m θ : ℝ) :=
  ∃ γ a b : ℝ, 0 < γ ∧ a < 1 ∧ 19/20 ≤ b ∧ (∀ d : ℕ, 2 ≤ d → PlaneLine d γ a b) ∧
    a+b*m+(1-a)*θ+γ*L0 < p0

structure UpperWindow (m θ δ : ℝ) : Prop where
  cost : 0 < m
  rangeθ : θ < 1
  verified : Checked (pen m θ) (tilt m θ) (Real.sqrt (eRate m θ))
  lower : δ - 0.0005 < 1000000 * (p0-pUpper m θ)
  upper : 1000000 * (p0-pUpper m θ) < δ + 0.0005
  gap : pUpper m θ < p0

theorem UpperWindow.cert {δ : ℝ} (ok : UpperWindow m θ δ) : Exclusion m θ := by
  let c := ok.verified
  refine ⟨_,_,_,c.penalty,c.cap,le_trans ?_ c.price,fun _ hd => c.line hd,?_⟩
  · norm_num
  · exact lt_of_eq_of_lt (two_rates ok.cost ok.rangeθ c.penalty) ok.gap

end

noncomputable section

def eyB (m t : Band) := quot m (sub (int 1) t)
def elB (t : Band) := root (quot (pt 4000000000000) (sub (int 1) t))
def tiltB (m t : Band) :=
  let y := eyB m t
  add (add (elB t) (quot y (int 2))) (mul (int 2) (root (quot y (int 3))))
def penB (m t : Band) := quot (gb (tiltB m t)) (mul (int 2) (elB t))
def puB (m t : Band) :=
  let j := jb (tiltB m t)
  add t (mul (sub (int 1) t) (add j (mul (pt 1520000000000000) (eyB m t))))
def gapB (m t : Band) := sub (pt 785940000000000) (puB m t)
def window (m t d : Band) :=
  let gap := mul (int 1000000) (gapB m t)
  let eps := pt 500000000000
  checks (penB m t) (tiltB m t) (root (eyB m t)) &&
    test (sub d eps) gap && test gap (add d eps) && posB (gapB m t)

variable {m t d : Band} {x y δ : ℝ}

theorem heB (p : Holds m x) (q : Holds t y) : Holds (eyB m t) (eRate x y) :=
  Box.div p (minus h1 q)
theorem hellB (q : Holds t y) : Holds (elB t) (ell y) :=
  Box.sqrt (Box.div (exactPoint 4000000000000 (by norm_num [K,L0])) (minus h1 q))
theorem htiltB (p : Holds m x) (q : Holds t y) : Holds (tiltB m t) (tilt x y) :=
  plus (plus (hellB q) (Box.div (heB p q) h2)) (times h2 (Box.sqrt (Box.div (heB p q) h3)))
theorem hpenB (p : Holds m x) (q : Holds t y) : Holds (penB m t) (pen x y) :=
  Box.div (hg (htiltB p q)) (times h2 (hellB q))
theorem hpuB (p : Holds m x) (q : Holds t y) : Holds (puB m t) (pUpper x y) :=
  plus q (times (minus h1 q) (plus (hj (htiltB p q)) (times h152 (heB p q))))

theorem window_correct (p : Holds m x) (q : Holds t y) (r : Holds d δ)
    (hm : 0 < x) (ht : y < 1) (ok : window m t d) : UpperWindow x y δ := by
  unfold window at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := ok
  have eps : Holds (pt 500000000000) 0.0005 := exactPoint _ (by norm_num [K])
  have gp : Holds (gapB m t) (p0 - pUpper x y) :=
    minus (exactPoint 785940000000000 (by norm_num [K,p0])) (hpuB p q)
  have scale : Holds (Box.int 1000000) 1000000 := by norm_num [Box.int,Holds,K,pt]
  exact ⟨hm,ht,checked_of_box (hpenB p q) (htiltB p q) (Box.sqrt (heB p q)) a,
    Box.lt (minus r eps) (times scale gp) b,Box.lt (times scale gp) (plus r eps) c,
    sub_pos.mp (Box.gt gp e)⟩

end
end Birrell.Nine
