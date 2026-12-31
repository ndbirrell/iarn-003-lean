module

public import Birrell.LatGeometry

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open scoped ComplexConjugate
noncomputable section


private theorem var_bound (f : Fin 3 → ℝ) :
    var3 f ≤ ∑ i, (f i)^2 := by
  have e : var3 f = (∑ i, (f i)^2) - (∑ i,f i)^2/3 := by
    simp only [var3,Fin.sum_univ_three]
    ring
  rw [e]
  exact sub_le_self _ (by positivity)

private theorem var_box {x : Fin 3 → ℝ} {d : ℝ} (h : ∀ i, 0 ≤ x i ∧ x i ≤ d) :
    var3 x ≤ 2/3*d^2 := by
  have e := (h 0).1.trans (h 0).2
  have a : d*(x 0+x 1+x 2) ≤ d^2 + x 0*x 1 + x 1*x 2 + x 2*x 0 := by
    rcases e.eq_or_lt with l | l
    · have k (i) := le_antisymm ((h i).2.trans l.ge) (h i).1
      simp [k,← l]
    apply le_of_mul_le_mul_left _ l
    have n (i) := sub_nonneg.mpr (h i).2
    have p := mul_nonneg (mul_nonneg (n 0) (n 1)) (n 2)
    have q := mul_nonneg (mul_nonneg (h 0).1 (h 1).1) (h 2).1
    linarith only [p,q]
  have u (i) := mul_le_mul_of_nonneg_left (h i).2 (h i).1
  linarith only [u 0,u 1,u 2,a,var_pairs x]

private theorem perturb3 (a b x : ℝ) :
    (a+b+8*x)^2 ≤ 61/10*(a^2/2 + 10*b^2 + 16*x^2) := by
  linarith only [sq_nonneg (a-20*b),sq_nonneg (8*x-40*b),sq_nonneg (2*a-8*x)]

private theorem perturb_sum {k U a b x : Fin 3 → ℝ}
    (h : ∀ i, U i = k i+a i+b i+8*x i) :
    var3 (fun i => k i-U i) ≤ 61/10*(var3 a/2 + 10*var3 b + 16*var3 x) := by
  let t := fun i => k i-U i
  have l (i j : Fin 3) :
      (t i-t j)^2 ≤ 61/10*((a i-a j)^2/2+10*(b i-b j)^2+16*(x i-x j)^2) := by
    unfold t
    rw [h i,h j]
    linarith only [perturb3 (a i-a j) (b i-b j) (x i-x j)]
  change var3 t ≤ _
  linarith only [var_pairs a,var_pairs b,var_pairs x,var_pairs t,l 0 1,l 1 2,l 2 0]

private theorem perturb_bound {q : ℝ} {k U x a b : Fin 3 → ℝ}
    (hq : 0 ≤ q) (hs : q ≤ 1/200)
    (hk : ∀ i, 0 ≤ k i) (hm : (∑ i,k i) ≤ 1)
    (pert : ∀ i, U i = k i + a i + b i + 8*x i ∧ |a i| ≤ 2*Real.sqrt (k i)*q ∧
      |b i| ≤ 2*q^2 ∧ 0 ≤ x i ∧ x i ≤ 5*q/8) :
    var3 (fun i => k i - U i) ≤ 38*q^2 := by
  have p (i) : a i ^ 2 ≤ 4*k i*q^2 := by
    have t := pow_le_pow_left₀ (abs_nonneg _) (pert i).2.1 2
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (hk i)] at t
    norm_num at t
    exact t
  have u (i) : b i ^ 2 ≤ q^2/10000 := by
    have t := pow_le_pow_left₀ (abs_nonneg _) (pert i).2.2.1 2
    rw [sq_abs] at t
    linarith only [t,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hs 2) (sq_nonneg q)]
  have f : var3 a ≤ 4*q^2 := by
    apply (var_bound a).trans
    rw [Fin.sum_univ_three]
    rw [Fin.sum_univ_three] at hm
    linarith only [p 0,p 1,p 2,mul_le_mul_of_nonneg_right hm (sq_nonneg q)]
  have g : var3 b ≤ 3*q^2/10000 := by
    apply (var_bound b).trans
    rw [Fin.sum_univ_three]
    linarith only [u 0,u 1,u 2]
  have j := var_box (x:=x) (fun i => (pert i).2.2.2)
  have k' := perturb_sum (k:=k) (U:=U) (a:=a) (b:=b) (x:=x) (fun i => (pert i).1)
  linarith only [k',f,g,j,sq_nonneg q]

private theorem weighted_var (k U : Fin 3 → ℝ) :
    var3 k ≤ 400/309*var3 U + 400/91*var3 (fun i => k i-U i) := by
  let y := fun i => k i - U i
  have a (i j : Fin 3) : (k i-k j)^2 ≤ 400/309*(U i-U j)^2+400/91*(y i-y j)^2 := by
    unfold y
    linarith only [sq_nonneg (400*(U i-U j)-309*(k i-k j))]
  change var3 k ≤ 400/309*var3 U + 400/91*var3 y
  linarith only [var_pairs k,var_pairs U,var_pairs y,a 0 1,a 1 2,a 2 0]

private theorem root_var {U : Fin 3 → ℝ}
    (hu : ∀ i, 0 ≤ U i) (hm : (∑ i,U i) ≤ 1.03) :
    var3 U ≤ 2.06 * var3 (fun i => Real.sqrt (U i)) := by
  let f := fun i => Real.sqrt (U i)
  have k (i) : f i^2 = U i := Real.sq_sqrt (hu i)
  have d (i j : Fin 3) (u : U i+U j ≤ 1.03) :
      (U i-U j)^2 ≤ 2.06*(f i-f j)^2 := by
    have t : (f i+f j)^2 ≤ 2.06 := by
      linarith only [k i,k j,sq_nonneg (f i-f j),u]
    rw [← k i,← k j]
    linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg (f i-f j))]
  rw [Fin.sum_univ_three] at hm
  change var3 U ≤ 2.06 * var3 f
  linarith only [var_pairs U,var_pairs f,d 0 1 (by linarith only [hm,hu 2]),
    d 1 2 (by linarith only [hm,hu 0]),d 2 0 (by linarith only [hm,hu 1])]

/-- Appendix D scalar bound for the binary term entering the plane lines.
Weighted squares avoid divisions by the total perturbation or its variance. -/
theorem local_binary {q z r : ℝ} {k U x a b : Fin 3 → ℝ}
    (hq : 0 ≤ q) (hs : q ≤ 1/200) (hz : 0 ≤ z) (ht : z ≤ 1/3) (hr : 0 ≤ r)
    (hk : ∀ i, 0 ≤ k i) (hu : ∀ i, 0 ≤ U i) (norm : (∑ i,k i) = 1-r^2)
    (geo : (∑ i,k i) ≤ sz z + 3/8*var3 k)
    (total : (∑ i,U i) ≤ (∑ i,k i) + (6+2*r)*q-7*q^2)
    (pert : r < 1/4 → ∀ i, U i = k i + a i + b i + 8*x i ∧
      |a i| ≤ 2*Real.sqrt (k i)*q ∧ |b i| ≤ 2*q^2 ∧ 0 ≤ x i ∧ x i ≤ 5*q/8) :
    1/2 + q/2 + (∑ i, Real.sqrt (U i))/6 ≤ win z + 1.52*q := by
  have sz0 : 15/16 ≤ sz z := by unfold sz;nlinarith
  have mild : ∑ i,U i ≤ 1.03 := by
    nlinarith only [total,norm,sq_nonneg (r-q),sq_nonneg q,hs]
  let g := fun i => Real.sqrt (U i)
  have sharp : (∑ i,U i)-var3 g ≤ sz z+6.79*q := by
    rcases lt_or_ge r (1/4) with l | l
    · have h := perturb_bound hq hs hk (by nlinarith only [norm,sq_nonneg r]) (pert l)
      have root : var3 U ≤ 2.06 * var3 g := root_var hu mild
      linarith only [total,geo,weighted_var k U,h,root,mul_le_mul_of_nonneg_right l.le hq,
        mul_le_mul_of_nonneg_left hs hq,hq]
    · have p : 0 ≤ var3 g := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have k' : 0 ≤ (r-1/4)*(r+1/4-2*q) :=
        mul_nonneg (sub_nonneg.mpr l) (by linarith only [hr,hs])
      linarith only [total,norm,p,k',sz0,hq,sq_nonneg q]
  have w (i) : g i^2 = U i := Real.sq_sqrt (hu i)
  have a : (∑ i,g i)^2 = 3*((∑ i,U i)-var3 g) := by
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    linarith only [var_pairs g,w 0,w 1,w 2]
  have p : 5/9 ≤ Real.sqrt (sz z/3) := Real.le_sqrt_of_sq_le (by linarith)
  have h : ∑ i,g i ≤ 3*Real.sqrt (sz z/3) + 6.12*q := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [a,sharp,mul_le_mul_of_nonneg_right p hq,hq,sq_nonneg q,
      Real.sq_sqrt (by linarith : 0 ≤ sz z/3)]
  change 1/2 + q/2 + (∑ i,g i)/6 ≤ _
  unfold win
  linarith only [h]

/-- Global affine ceiling for the same three-dimensional vector of
squared-bias majorants, with no small-leakage hypothesis. -/
theorem global_binary {q : ℝ} {U : Fin 3 → ℝ} (hq : 0 ≤ q)
    (hu : ∀ i, 0 ≤ U i) (total : (∑ i,U i) ≤ 1+6*q) :
    1/2 + q/2 + (∑ i, Real.sqrt (U i))/6 ≤
      1/2 + Real.sqrt 3/6 + (1/2+Real.sqrt 3/2)*q := by
  let g := fun i => Real.sqrt (U i)
  have w (i) : g i^2 = U i := Real.sq_sqrt (hu i)
  have h : (∑ i,g i)^2 = 3*((∑ i,U i)-var3 g) := by
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    linarith only [var_pairs g,w 0,w 1,w 2]
  have d : 0 ≤ var3 g := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have g' : ∑ i,g i ≤ Real.sqrt 3 * (1+3*q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [h,total,d,sq_nonneg q]
  change 1/2 + q/2 + (∑ i,g i)/6 ≤ _
  linarith only [g']

end
end Birrell.Lat

