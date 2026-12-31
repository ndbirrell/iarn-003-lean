module

public import Birrell.NineDefs

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
noncomputable section


/-- All intervals use rational endpoints spaced by one unit in
the fifteenth decimal place. -/
def step : ℝ := 0.000000000000001

def RootBox (x a : ℝ) : Prop :=
  0 < a ∧ a^2 < x ∧ x < (a+step)^2

theorem rootBox {x a : ℝ} (h : RootBox x a) :
    a < Real.sqrt x ∧ Real.sqrt x < a+step := by
  obtain ⟨p,q,r⟩ := h
  exact ⟨(Real.lt_sqrt p.le).mpr q,
    (Real.sqrt_lt ((sq_nonneg _).trans q.le) (by unfold step; positivity)).mpr r⟩

/-- Latitude choice for the last column, including the specified
downward rounding to a multiple of 10⁻⁸. -/
def pairLatitude (m θ : ℝ) : ℝ :=
  let e := m/(1-θ)
  let v := (Real.sqrt (3*L0/(1-θ)) + Real.sqrt (4*e))/Real.sqrt (3-4*e)
  (⌊100000000 * (v * Real.sqrt (2-v^2))⌋₊ : ℝ) / 100000000

def FloorChecks (m θ z c f g : ℝ) (n : ℕ) : Prop :=
  let v := (f+c)/(g+step)
  let w := (f+step+(c+step))/g
  RootBox (3*L0/(1-θ)) f ∧ RootBox (3-C (m/(1-θ))) g ∧
  0 < v ∧ w < 1 ∧ z = (n:ℝ)/100000000 ∧
  z^2 < v^2*(2-w^2) ∧ w^2*(2-v^2) < (z+1/100000000)^2

private theorem floor_eq {v w z y : ℝ} {n : ℕ} (hy : v < y) (hy' : y < w)
    (hv : 0 < v) (hw : w < 1) (hz : z = (n:ℝ)/100000000)
    (lo : z^2 < v^2*(2-w^2)) (hi : w^2*(2-v^2) < (z+1/100000000)^2) :
    z = (⌊100000000 * (y * Real.sqrt (2-y^2))⌋₊ : ℝ) / 100000000 := by
  have hz' : 0 ≤ z := by rw [hz]; positivity
  have p := hv.trans hy
  have q := p.trans hy'
  have l := (sq_lt_sq₀ hv.le p.le).mpr hy
  have r := (sq_lt_sq₀ p.le q.le).mpr hy'
  have k : 0 ≤ 2-w^2 := by nlinarith only [hw,q]
  have g : 0 ≤ 2-y^2 := by linarith
  have s : (y * Real.sqrt (2-y^2))^2 = y^2*(2-y^2) := by
    rw [mul_pow,Real.sq_sqrt g]
  have t : z < y * Real.sqrt (2-y^2) := by
    apply (sq_lt_sq₀ hz' (by positivity)).mp
    rw [s]
    exact lo.trans_le (mul_le_mul l.le (by linarith) k (sq_nonneg _))
  have u : y * Real.sqrt (2-y^2) < z + 1/100000000 := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [s]
    exact lt_of_le_of_lt (mul_le_mul r.le (by linarith) g (sq_nonneg _)) hi
  rw [show ⌊100000000 * (y * Real.sqrt (2-y^2))⌋₊ = n from
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith only [t,hz],by linarith only [u,hz]⟩]
  exact hz

theorem pair_latitude {m θ z c f g : ℝ} {n : ℕ}
    (rc : RootBox (C (m/(1-θ))) c) (h : FloorChecks m θ z c f g n) :
    z = pairLatitude m θ := by
  obtain ⟨rf,rg,l,r,a,b,d⟩ := h
  have h₁ := rootBox rf
  have h₂ := rootBox rg
  have h₃ := rootBox rc
  have p := rg.1.trans h₂.1
  have lower := div_lt_div₀ (add_lt_add h₁.1 h₃.1) h₂.2.le
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) p
  have upper := div_lt_div₀ (add_lt_add h₁.2 h₃.2) h₂.1.le
      (add_nonneg ((Real.sqrt_nonneg _).trans h₁.2.le)
        ((Real.sqrt_nonneg _).trans h₃.2.le)) rg.1
  exact floor_eq lower upper l r a b d

end
end Birrell.Nine
