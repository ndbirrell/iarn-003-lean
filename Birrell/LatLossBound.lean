module

public import Birrell.LatCalcCoords

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
noncomputable section


private theorem scaled_sum (s : ℝ) (f p r : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hr : ∀ i, 0 ≤ r i) (b : ∀ i, f i ^ 2 * s^2 ≤ p i * r i) :
    (∑ i, f i)*s ≤ Real.sqrt ((∑ i, p i)*(∑ i, r i)) := by
  have m (i : Fin 3) :
      f i*s ≤ Real.sqrt (p i) * Real.sqrt (r i) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (hp i),Real.sq_sqrt (hr i)]
    exact b i
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun i _ => m i)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (mul_nonneg (Finset.sum_nonneg (fun i _ => hp i))
    (Finset.sum_nonneg (fun i _ => hr i)))]
  simpa only [Real.sq_sqrt (hp _),Real.sq_sqrt (hr _)] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (r i))

private theorem dispersion (x : Fin 3 → ℝ) : (∑ i, x i)^2 ≤ 3*∑ i, x i ^ 2 := by
  simp only [Fin.sum_univ_three]
  linarith only [sq_nonneg (x 0-x 1),sq_nonneg (x 0-x 2),sq_nonneg (x 1-x 2)]

private theorem exterior {q : ℝ} {v t : Fin 3 → ℝ} (p c : Fin 3 → ℝ)
    (hp : ∑ i, p i = 1) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, t i ≤ 4*q)
    (hq : 0 ≤ q) (hc : ∑ i, c i ≤ 1)
    (b : ∀ i, v i + p i ^ 2 + c i ^ 2 ≤ p i) :
    Real.sqrt ((∑ i, v i)*(∑ i, t i)) ≤ 2*Real.sqrt (q/3)*(2-∑ i, c i) := by
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => b i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hp] at e
  have m := dispersion p
  rw [hp] at m
  have u : 3*(∑ i, v i) ≤ (2-∑ i, c i)^2 := by
    linarith only [m,e,dispersion c,sq_nonneg (1-∑ i, c i)]
  have cp : 0 ≤ 2 - ∑ i, c i := by linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have n := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hv i)
  linarith only [mul_le_mul_of_nonneg_right u hq,mul_le_mul_of_nonneg_left ht n]

private theorem cap_amp {z : ℝ} (hz : 0 ≤ z) (hl : z ≤ 1/3) :
    Real.sqrt ((1+z)/2)-Real.sqrt ((1-z)/2) = u z := by
  have e : Real.sqrt ((1+z)/2)*Real.sqrt ((1-z)/2) = rad z/2 := by
    apply (sq_eq_sq₀ (by positivity) (by unfold rad;positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith),div_pow,(rad_unit hz hl).1]
    ring
  have c : Real.sqrt ((1-z)/2) ≤ Real.sqrt ((1+z)/2) := Real.sqrt_le_sqrt (by linarith)
  apply (sq_eq_sq₀ (sub_nonneg.mpr c) (u_range hz hl).1).mp
  rw [sub_sq,Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith),u_sq hz hl]
  linarith

private theorem scale_loss {q z : ℝ} (hq : 0 ≤ q) (h' : q ≤ 1/200)
    (hz : 0 ≤ z) (hl : z ≤ 1/3) :
    u z - q/2 ≤ u z * Real.sqrt (1-4*q) ∧
    2*Real.sqrt (q/3) ≤ Real.sqrt ((1-z)/2) * Real.sqrt (1-4*q) := by
  let s := Real.sqrt (1-4*q)
  have ss : s^2 = 1-4*q := Real.sq_sqrt (by linarith)
  have sg : 0 ≤ s := Real.sqrt_nonneg _
  have a : 24/25 ≤ s := by nlinarith
  have j : 0 ≤ 1-s := by nlinarith
  have c : u z ≤ 6/25 := by
    have h := rad_unit hz hl
    have g : 589/625 ≤ rad z := by nlinarith [h.1,h.2.1]
    nlinarith [u_sq hz hl]
  constructor
  · change u z - q/2 ≤ u z * s
    linarith only [ss,mul_le_mul_of_nonneg_right c j,mul_le_mul_of_nonneg_right a j,j]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith)]
    nlinarith

/-- Cauchy--Schwarz for the three measured blocks, including the
exterior correction. The only scalar inputs are the block bounds,
normalization and nonnegativity of their squared norms. -/
theorem loss_bound {q z : ℝ} {p r c v t m g h : Fin 3 → ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1/200) (hz : 0 ≤ z) (_hz' : z ≤ 1)
    (hp : ∑ i, p i = 1) (hr : ∑ i, r i = 1) (ht : ∑ i, t i ≤ 4*q)
    (a : ∀ i, 0 ≤ p i ∧ 0 ≤ r i ∧ 0 ≤ c i ∧ 0 ≤ v i ∧ 0 ≤ t i ∧ 0 ≤ m i ∧
      c i ^ 2 ≤ p i * r i ∧ v i + p i ^ 2 + c i ^ 2 ≤ p i ∧
      g i ^ 2 * (1-4*q) ≤ p i * m i ∧ h i ^ 2 * (1-4*q) ≤ v i * t i ∧
      Real.sqrt ((1+z)/2)*p i - Real.sqrt ((1-z)/2)*c i ≤ g i+h i) :
    u (min z (1/3)) - q/2 - 2*Real.sqrt (q/3) ≤ Real.sqrt (∑ i, m i) := by
  have np (i) := (a i).1
  have nr (i) := (a i).2.1
  have nc (i) := (a i).2.2.1
  have nv (i) := (a i).2.2.2.1
  have nt (i) := (a i).2.2.2.2.1
  have nm (i) := (a i).2.2.2.2.2.1
  have f (i) := (a i).2.2.2.2.2.2
  have c1 : ∑ i, c i ≤ 1 := by
    have e := scaled_sum 1 c p r np nr (fun i => by simpa using (f i).1)
    simpa [hp,hr] using e
  let s := Real.sqrt (1-4*q)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s^2 = 1-4*q := Real.sq_sqrt (by linarith)
  have bl := scaled_sum s g p m np nm (fun i => by rw [ss];exact (f i).2.2.1)
  rw [hp,one_mul] at bl
  have bh := (scaled_sum s h v t nv nt (fun i => by rw [ss];exact (f i).2.2.2.1)).trans
    (exterior p c hp nv ht hq c1 (fun i => (f i).2.1))
  let w := min z (1/3)
  have wz : w ≤ z := min_le_left _ _
  have wr : w ≤ 1/3 := min_le_right _ _
  have wl : 0 ≤ w := le_min hz (by norm_num)
  have le (i) : Real.sqrt ((1+w)/2)*p i - Real.sqrt ((1-w)/2)*c i ≤ g i+h i :=
    (sub_le_sub (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (np i))
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (nc i))).trans (f i).2.2.2.2
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => le i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hp,mul_one] at b
  obtain ⟨l,r⟩ := scale_loss hq hq' wl wr
  rw [← cap_amp wl wr] at l
  have d := mul_le_mul_of_nonneg_right r (sub_nonneg.mpr c1)
  change u w - q/2 - _ ≤ _
  rw [← cap_amp wl wr]
  unfold s at *
  linarith only [l,d,mul_le_mul_of_nonneg_right b s0,bl,bh]

end
end Birrell.Lat
