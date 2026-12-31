module

public import Birrell.LatDefs

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat.Trine
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


def rate (a b c m n : ℝ) :=
  (n^2+(m*a+n*b)^2 + 2*((n*a)^2+(-m*b)^2 - n*a*(-m*b)) + 3*c^2/2)/4

private theorem scale_rate {z x a b t c m n : ℝ} (hx : 0 ≤ x)
    (ht : t^2 = 1-4*x/3) (hc : c^2 = 4*x/3) (hn : 1/2 ≤ n^2)
    (r : rate a b 0 m n = win z) :
    win z - x/2 ≤ rate (t*a) (t*b) c m n ∧
    (x=0 → rate (t*a) (t*b) c m n = win z) := by
  have w : win z ≤ 7/8 := by
    have b : Real.sqrt (sz z/3) ≤ 3/4 := by
      apply Real.sqrt_le_iff.mpr
      unfold sz
      constructor <;> nlinarith [sq_nonneg (1-3*z)]
    unfold win;linarith
  have j : rate (t*a) (t*b) c m n =
      t^2 * rate a b 0 m n + (1-t^2) * n^2/4 + 3*c^2/8 := by
    unfold rate;ring
  rw [j,r,ht,hc]
  constructor
  · nlinarith only [hx,mul_le_mul_of_nonneg_left w hx,mul_le_mul_of_nonneg_left hn hx]
  · intro e;rw [e];ring

private theorem params {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    ∃ a b m n : ℝ, a^2+b^2=1 ∧ a-b=u z ∧ m^2+n^2=1 ∧ 1/2 ≤ n^2 ∧
    rate a b 0 m n = win z := by
  let a := Real.sqrt ((1+z)/2)
  let b := Real.sqrt ((1-z)/2)
  let r := rad z
  let v := Real.sqrt (sz z / 3)
  let s := 4*v
  have a2 : a^2 = (1+z)/2 := Real.sq_sqrt (by linarith)
  have b2 : b^2 = (1-z)/2 := Real.sq_sqrt (by linarith)
  have r2 : r^2 = 1-z^2 := Real.sq_sqrt (by nlinarith)
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have ab : 2*a*b = r := by
    apply (sq_eq_sq₀ (by positivity) r0).mp
    rw [mul_pow,mul_pow,a2,b2,r2];ring
  have sub : a-b = u z := by
    rw [u,show 1-rad z = (a-b)^2 by change 1-r = _; nlinarith]
    exact (Real.sqrt_sq (by nlinarith)).symm
  have v2 : v^2 = sz z / 3 := Real.sq_sqrt (by unfold sz;nlinarith)
  have s2 : s^2 = (1+z)^2 + 4*r^2 := by
    rw [show s=4*v by rfl,mul_pow,v2,r2,sz];ring
  have s0 : 0 < s := by
    have : 0 ≤ s := by unfold s v;positivity
    nlinarith
  let h := (1+z)/s
  have hs : h*s = 1+z := div_mul_cancel₀ _ s0.ne'
  have hl : 0 ≤ h := by unfold h;positivity
  have hu : h ≤ 1 := (div_le_one s0).mpr (by nlinarith)
  let m := Real.sqrt ((1-h)/2)
  let n := Real.sqrt ((1+h)/2)
  have m2 : m^2 = (1-h)/2 := Real.sq_sqrt (by linarith)
  have n2 : n^2 = (1+h)/2 := Real.sq_sqrt (by linarith)
  have mn : m*n*s = r := by
    apply (sq_eq_sq₀ (by unfold m n; positivity) r0).mp
    rw [mul_pow,mul_pow,m2,n2]
    linear_combination 1/4*s2 - (h*s+1+z)/4*hs
  refine ⟨a,b,m,n,by linarith,sub,by linarith,by linarith,?_⟩
  have e : rate a b 0 m n = 1/2 + h*(1+z)/8 + r*m*n/2 := by
    unfold rate
    rw [add_sq,mul_pow,mul_pow,mul_pow,mul_pow,neg_sq,a2,b2,m2,n2]
    linear_combination m*n/2*ab
  rw [e,show win z = 1/2 + s/8 by unfold win s v;ring]
  apply mul_right_cancel₀ s0.ne'
  linear_combination (1+z)/8*hs + r/2*mn - 1/8*s2

theorem coefficients {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/200)
    (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    ∃ a b c m n : ℝ, a^2+b^2+c^2=1 ∧ m^2+n^2=1 ∧ c^2=4*x/3 ∧
      a-b-c=u z * Real.sqrt (1-4*x/3) - 2*Real.sqrt (x/3) ∧
      win z - x/2 ≤ rate a b c m n ∧ (x=0 → rate a b c m n=win z) := by
  obtain ⟨a,b,m,n,p,r,j,k,d⟩ := params hz hz'
  let t := Real.sqrt (1-4*x/3)
  let c := 2*Real.sqrt (x/3)
  have ht : t^2 = 1-4*x/3 := Real.sq_sqrt (by linarith)
  have hc : c^2 = 4*x/3 := by unfold c;rw [mul_pow,Real.sq_sqrt (by positivity)];ring
  refine ⟨t*a,t*b,c,m,n,?_,j,hc,?_,scale_rate hx ht hc k d⟩
  · rw [mul_pow,mul_pow,← mul_add,p,ht,hc];ring
  · rw [← mul_sub,r,mul_comm t]

end
end Birrell.Lat.Trine
