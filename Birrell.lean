module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field

/-! Scalar certificates for Birrell, Paper 2, Appendix B.
The interface to the outstanding operator estimates is explicit below. -/
@[expose] public section

set_option autoImplicit false
namespace Birrell
noncomputable section

def u : ℝ := 31 / 100
def D (q : ℝ) : ℝ := u + 33 * q^2
def P₀ (q : ℝ) : ℝ :=
  D q * (1 - 8*q - 8*q^2 - 96*u/33) + 216*u*q^2
def Q (q a b : ℝ) : ℝ :=
  D q * (3*a + 6*b*q - 4*u - 33*q^2 - (1-q)^2/(3*u)) - 3*q*(1-q)

/-- A centred quadratic plus a nonnegative remainder on [0,.11].
The remainder is its endpoint chord plus a nonnegative concavity term. -/
private theorem certify {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 11/100)
    (c r C d A B F : ℝ) (hr : 0 < r) (hd : d^2 < 4*r*C)
    (ha : 0 ≤ A) (hb : 0 ≤ A + B*(11/100)) (hf : 0 ≤ F) :
    0 < C + d*(q-c) + (q-c)^2*(r + (A + B*q + F*q*(11/100-q))) := by
  have chord : 0 ≤ A + B*q := by
    linarith only [mul_nonneg ha (sub_nonneg.mpr hi), mul_nonneg hb lo]
  have rest := add_nonneg chord (mul_nonneg (mul_nonneg hf lo) (sub_nonneg.mpr hi))
  have pos : 0 < C + d*(q-c) + r*(q-c)^2 := by
    apply pos_of_mul_pos_right _ hr.le
    linarith only [sq_nonneg (2*r*(q-c)+d), hd]
  linarith only [pos, mul_nonneg (sq_nonneg (q-c)) rest]

theorem P_pos {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 11/100) : 0 < P₀ q := by
  have h := certify lo hi (1/50) 23 (49587/8593750) (-1507/15625)
    (21152/625) (-1518/5) 264 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  unfold P₀ D u
  linarith only [h]

theorem Q₉_pos {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 11/100) :
    0 < Q q (7795/10000) (9/8) := by
  have h := certify lo hi (3/100) 7 (8176373/9300000000) (2135099/93000000)
    (91867/116250) (158961/1550) (34859/31) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  unfold Q D u
  ring_nf at h ⊢
  exact h

theorem Q₁₉_pos {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 11/100) :
    0 < Q q (79155/100000) (19/20) := by
  have h := certify lo hi (1/25) (243/25) (760249/1550000000) (-457067/7750000)
    (1541/372000) (140789/3100) (34859/31) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  unfold Q D u
  ring_nf at h ⊢
  exact h

/-- The two radical terms of the question-wise Cauchy estimate are y,z.
s = sqrt t, e = ‖E‖². We use upper bounds where equalities also suffice. -/
structure Shallow (p q : ℝ) where
  s : ℝ
  x : ℝ
  e : ℝ
  A : ℝ
  X : ℝ
  y : ℝ
  z : ℝ
  diag : (1-4*q)^2*x^2 ≤ 12*q^2*e
  retained : A ≤ 2/3*(1-q)^2 + 2*x^2 - e
  cross : X ≤ q*(1-q) - 3*x^2
  y_sq : y^2 ≤ (6+2*s^2)*A
  z_sq : z^2 ≤ 12*(1-s^2)*X
  A_nn : 0 ≤ A
  X_nn : 0 ≤ X
  s_sq : s^2 ≤ 1
  success : 6*(p-1/2) ≤ 4*s*x + y + z

private theorem D_pos (q : ℝ) : 0 < D q := by
  unfold D u
  positivity

/-- Young's inequality applied to a term whose square is bounded by 4ab. -/
private theorem young {a b c v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 < v)
    (hc : c^2 ≤ 4*a*b) : c*v ≤ a*v^2+b := by
  have h : 0 ≤ a*v^2+b := by positivity
  by_contra! hneg
  have hsq := mul_self_lt_mul_self h hneg
  linarith only [hsq, sq_nonneg (a*v^2-b), mul_le_mul_of_nonneg_right hc (sq_nonneg v)]

set_option maxHeartbeats 1000000 in
/-- The complete scalar elimination after Cauchy. Scaling by D and q²
avoids division by q and retains the diagonal term from (B4). -/
theorem shallow {p q a b : ℝ} (w : Shallow p q) (lo : 0 < q) (hi : q ≤ 11/100)
    (good : 0 < Q q a b) : p ≤ (1+a)/2 + b*q := by
  have hd := D_pos q
  have yy : w.y ≤ (3+w.s^2)*u + w.A/(2*u) := by
    have h := young (a := 3+w.s^2) (b := w.A/2) (c := w.y) (v := u)
      (by positivity) (by linarith [w.A_nn]) (by unfold u; norm_num)
      (by linarith only [w.y_sq])
    unfold u at h ⊢
    ring_nf at h ⊢
    linarith only [h]
  have zz : w.z*D q ≤ (1-w.s^2)*(D q)^2 + 3*w.X :=
    young (by linarith [w.s_sq]) (by linarith [w.X_nn]) hd (by linarith [w.z_sq])
  have start : 6*(p-1/2)*D q ≤
      (4*w.s*w.x + (3+w.s^2)*u + (2/3*(1-q)^2 + 2*w.x^2 - w.e)/(2*u))*D q
      + (1-w.s^2)*(D q)^2 + 3*(q*(1-q) - 3*w.x^2) := by
    have aux := mul_le_mul_of_nonneg_right w.retained hd.le
    have a₁ := mul_le_mul_of_nonneg_right w.success hd.le
    have a₂ := mul_le_mul_of_nonneg_right yy hd.le
    unfold u at a₂ ⊢
    ring_nf at a₂ ⊢
    linarith only [a₁, a₂, zz, w.cross, aux]
  have rem : 0 ≤ 33*q^2*D q*w.s^2 - 4*w.s*w.x*D q +
      D q*w.e/(2*u) - D q*w.x^2/u + 9*w.x^2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 24*u*q^2 by unfold u; positivity)
    have h₁ := mul_nonneg (P_pos lo.le hi).le (sq_nonneg w.x)
    have h₂ := mul_nonneg hd.le (sub_nonneg.mpr w.diag)
    have h₃ := mul_nonneg hd.le (sq_nonneg (33*q^2*w.s-2*w.x))
    unfold P₀ D u at h₁
    unfold D u at h₂ h₃ ⊢
    ring_nf
    linarith only [h₁,h₂,h₃]
  apply le_of_mul_le_mul_right _ hd
  unfold Q D u at good
  unfold D u at start rem ⊢
  ring_nf at start rem good ⊢
  linarith only [start,rem,good]


/-- Scalar part of (B6). The one-zero input is the residual lower bound
from the two kernel vectors. The other two cases use squared Cauchy. -/
def RoundedInput (k : ℕ) (p : ℝ) : Prop :=
  match k with
  | 0 => p ≤ 7/8
  | 1 => (2/15 : ℝ)^2 ≤ 2/3 + 22/3*(3/10)^2 - 12*(3/10)*(p-1/2)
  | 2 => (6*(p-1/2))^2 ≤ 2/3*(8-2*2/3)
  | 3 => (6*(p-1/2))^2 ≤ 2/3*(8-2*3/3)
  | _ => False

theorem rounded (k : ℕ) (p : ℝ) (h : RoundedInput k p) :
    p ≤ 7/8 - (k:ℝ)/90 := by
  match k with
  | 0 => norm_num [RoundedInput] at h ⊢; exact h
  | 1 => norm_num [RoundedInput] at h ⊢; linarith
  | 2 => norm_num [RoundedInput] at h ⊢; nlinarith
  | 3 => norm_num [RoundedInput] at h ⊢; nlinarith
  | _+4 => exact False.elim h

/-- Finite mixtures preserve every affine upper bound. -/
theorem average {ι : Type*} [Fintype ι] (w p x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (a b : ℝ)
    (h : ∀ i, p i ≤ a + b*x i) :
    ∑ i, w i*p i ≤ a + b*(∑ i, w i*x i) := by
  calc
    _ ≤ ∑ i, w i*(a + b*x i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul,
        Finset.mul_sum]
      apply congrArg (a + ·)
      exact Finset.sum_congr rfl fun i _ => by ring

/-- The rounding distribution is supplied by the compression argument.
The weights may be correlated. Only their stated moments enter. -/
structure Steep (p q : ℝ) where
  W : ℝ
  W_nn : 0 ≤ W
  w : Fin 8 → ℝ
  k : Fin 8 → ℕ
  score : Fin 8 → ℝ
  hw : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  cases_bound : ∀ i, RoundedInput (k i) (score i)
  zeros : W/2 ≤ ∑ i, w i*(k i:ℝ)
  compression : p ≤ (∑ i, w i*score i) + q + Real.sqrt (q*W)/3

theorem steep {p q : ℝ} (hq : 0 ≤ q) (w : Steep p q) : p ≤ 7/8 + 6*q := by
  have hav := average w.w w.score (fun i => (w.k i:ℝ)) w.hw w.total (7/8) (-1/90)
    (fun i => by linarith only [rounded (w.k i) (w.score i) (w.cases_bound i)])
  have hs : Real.sqrt (q*w.W) ≤ 15*q + w.W/60 := by
    rw [Real.sqrt_mul hq]
    linarith only [sq_nonneg (Real.sqrt w.W - 30*Real.sqrt q),
      Real.sq_sqrt w.W_nn, Real.sq_sqrt hq]
  linarith only [hav, w.zeros, hs, w.compression]

def Lines (p q : ℝ) : Prop :=
  p ≤ 895775/1000000 + 19/20*q ∧
  p ≤ 88975/100000 + 9/8*q ∧
  p ≤ 7/8 + 6*q

/-- Conditional scalar version of (B1). This is not the quantum lemma. -/
theorem scalar_B1 {p q : ℝ} (hq : 0 ≤ q) (hp : p ≤ 1)
    (h : ∀ (_ : 0 < q) (_ : q ≤ 11/100), Shallow p q)
    (w : Steep p q) : Lines p q := by
  have h₆ := steep hq w
  refine ⟨?_, ?_, h₆⟩
  · by_cases lo : 0 < q
    · by_cases hi : q ≤ 11/100
      · linarith only [shallow (h lo hi) lo hi (Q₁₉_pos hq hi)]
      · linarith
    · linarith
  · by_cases lo : 0 < q
    · by_cases hi : q ≤ 11/100
      · linarith only [shallow (h lo hi) lo hi (Q₉_pos hq hi)]
      · linarith
    · linarith

theorem lift_lines {ι : Type*} [Fintype ι] (w p q cost : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (best : ∀ i, q i ≤ cost i) (h : ∀ i, Lines (p i) (q i)) :
    Lines (∑ i, w i*p i) (∑ i, w i*cost i) := by
  refine ⟨average w p cost hw total _ _ ?_, average w p cost hw total _ _ ?_,
    average w p cost hw total _ _ ?_⟩
  · intro i; linarith only [(h i).1, best i]
  · intro i; linarith only [(h i).2.1, best i]
  · intro i; linarith only [(h i).2.2, best i]

theorem interpolate {p q : ℝ} (h : Lines p q) :
    p ≤ 888238/1000000 + 13/8*q := by
  linarith only [h.2.1,h.2.2]

end
end Birrell

namespace Birrell

/-- Four-letter Parseval used in (B3), for any finite list of real coordinates.
For matrices one may index the real and imaginary parts separately. -/
theorem parseval {ι : Type*} [Fintype ι] (a b c d : ι → ℝ) :
    (∑ i, ((a i + b i - c i - d i)/4)^2) +
    (∑ i, ((a i - b i + c i - d i)/4)^2) +
    (∑ i, ((a i - b i - c i + d i)/4)^2) =
    (∑ i, (a i^2 + b i^2 + c i^2 + d i^2)/4) -
    ∑ i, ((a i + b i + c i + d i)/4)^2 := by
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Scalar diagonal identity in (B4) without division, including degenerate q.
Here z is the squared modulus of the chosen Gram coordinate. -/
theorem diagonal {q z t e : ℝ} (cost : t = 4*q*z)
    (gram : 1/4 = q*z + (1-q)/3*(1-z) + e) :
    12*q*e = (1-4*q)*(t-q) := by
  rw [cost]
  linarith only [congrArg (fun a : ℝ => 12*q*a) gram]

/-- The exact variance factor in (B4). E is the squared Frobenius norm.
Only the diagonal domination and Gram coordinate data are required. -/
theorem diagonal_bound {q x E : ℝ} (z t e : Fin 4 → ℝ)
    (cost : ∀ i, t i = 4*q*z i)
    (gram : ∀ i, 1/4 = q*z i + (1-q)/3*(1-z i) + e i)
    (variance : ∑ i, (t i-q)^2 = 12*x^2)
    (norm : ∑ i, e i^2 ≤ E) :
    (1-4*q)^2*x^2 ≤ 12*q^2*E := by
  have total : (1-4*q)^2 * (∑ i, (t i-q)^2) =
      (12*q)^2 * (∑ i, e i^2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_pow, ← mul_pow, diagonal (cost i) (gram i)]
  rw [variance] at total
  linarith only [total, mul_le_mul_of_nonneg_left norm (sq_nonneg q)]

/-- Coordinate version of the two-row norm bound in the k=1 case.
The signs have been absorbed into the coordinates d and f. -/
theorem two_rows (b d f : ℝ) :
    (b+d)^2 + (b+f)^2 ≤ 3*(b^2+d^2+f^2) := by
  linarith only [sq_nonneg (b-d-f), sq_nonneg (d-f)]

/-- The independent 13/8 route, after the two scalar Cauchy estimates.
y is the radical contribution to the score. -/
theorem direct {q x p y : ℝ} (hx : 0 ≤ x) (hxq : x ≤ q) (hp : p ≤ 1)
    (score : p ≤ 1/2 + 2*x/3 + y)
    (rad : 27*y^2 ≤ 4 + 28*q - 32*q^2 - 96*x^2) :
    p ≤ 88975/100000 + 13/8*q := by
  by_cases big : 68/1000 ≤ q
  · linarith
  let c := 38975/100000 + 13/8*q
  have slope : 0 ≤ 36*c - 108*(q+x) := by unfold c; linarith
  have endpoint : 0 < 27*(c-2*q/3)^2 - (4+28*q-128*q^2) := by
    unfold c
    linarith only [sq_nonneg (2*(152796875/1000000 : ℝ)*q-78304375/10000000)]
  have h : y^2 < (c-2*x/3)^2 := by
    linarith only [endpoint, rad, mul_nonneg (sub_nonneg.mpr hxq) slope]
  have pos : 0 ≤ c-2*x/3 := by unfold c; linarith
  have : y ≤ c-2*x/3 := by
    by_contra! gt
    linarith only [h, mul_self_lt_mul_self pos gt]
  unfold c at this
  linarith

/-- (B7) gives a counterexample to pairing the smaller intercept with
the smaller slope. This checks the formula, not the Gram realisation. -/
theorem wrong_pair :
    let q : ℝ := 44/1000
    let r := (1-q)/3
    88975/100000 + 19/20*q < 1/2 + r + Real.sqrt (q*r) := by
  dsimp
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 44/1000*((1-44/1000)/3) by norm_num)
  have hn := Real.sqrt_nonneg ((44:ℝ)/1000*((1-44/1000)/3))
  nlinarith

end Birrell
