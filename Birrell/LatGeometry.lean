module

public import Birrell.LatGeomParse

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open scoped ComplexConjugate
noncomputable section


/-- Dispersion by pairwise differences for three coordinates. -/
theorem var_pairs (a : Fin 3 → ℝ) :
    3*var3 a = (a 0-a 1)^2+(a 1-a 2)^2+(a 2-a 0)^2 := by
  simp only [var3,Fin.sum_univ_three]
  ring

theorem dispersion_sqrt {k : Fin 3 → ℝ} (hn : ∀ i, 0 ≤ k i) (h : ∑ j,k j ≤ 1) :
    var3 k ≤ 2*var3 (fun i => Real.sqrt (k i)) := by
  let b := fun i => Real.sqrt (k i)
  have d (i) : b i ^2 = k i := Real.sq_sqrt (hn i)
  have bound (i j : Fin 3) (p : k i + k j ≤ 1) :
      (k i - k j)^2 ≤ 2*(b i - b j)^2 := by
    have q : (b i+b j)^2 ≤ 2 := by
      linarith only [d i,d j,p,sq_nonneg (b i-b j)]
    rw [← d i,← d j]
    linarith only [mul_le_mul_of_nonneg_right q (sq_nonneg (b i-b j))]
  rw [Fin.sum_univ_three] at h
  change var3 k ≤ 2*var3 b
  linarith only [var_pairs k,var_pairs b,
    bound 0 1 (by linarith only [h,hn 2]),
    bound 1 2 (by linarith only [h,hn 0]),
    bound 2 0 (by linarith only [h,hn 1])]

theorem win_of_dispersion {z : ℝ} {k : Fin 3 → ℝ} (hn : ∀ i, 0 ≤ k i)
    (h : ∑ j,k j ≤ 1) (u : ∑ j,k j ≤ sz z + 3/8*var3 k) :
    1/2 + (∑ j, Real.sqrt (k j))/6 ≤ win z := by
  let b := fun i => Real.sqrt (k i)
  have d (i) : b i ^2 = k i := Real.sq_sqrt (hn i)
  have e : (∑ i, b i)^2 = 3*(∑ i,k i) - 3*var3 b := by
    rw [var_pairs,Fin.sum_univ_three,Fin.sum_univ_three]
    linear_combination 3*d 0 + 3*d 1 + 3*d 2
  have p : 0 ≤ var3 b := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have c : var3 k ≤ 2*var3 b := dispersion_sqrt hn h
  have a : (∑ i, b i)/3 ≤ Real.sqrt (sz z/3) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [e,p,c,u]
  unfold win
  change 1/2 + (∑ j, b j)/6 ≤ _
  linarith only [a]

/-- Paper 2, Lemma 11. The axis is oriented so the three selected
points have common nonnegative height z. The fourth point has height w.
Transverse coordinates are represented by complex numbers. -/
theorem lemma11_bound {z w : ℝ} {y : ℂ} {s : Fin 3 → ℂ} (hz : 0 ≤ z)
    (hw : w^2 + Complex.normSq y = 1) (hs : ∀ i, z^2 + Complex.normSq (s i) = 1) :
    let k := key z w y s
    (∑ j, k j) ≤ sz (min z (1/3)) + 3/8*var3 k ∧
    1/2 + (∑ j, Real.sqrt (k j))/6 ≤ win (min z (1/3)) := by
  have h := dispersion_bound hz hw hs
  refine ⟨h,win_of_dispersion ?_ (total_bound hw hs) h⟩
  intro i
  unfold key
  exact div_nonneg (add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num)

/-- Equilateral transverse triple at latitude z and the opposite pole.
Both inequalities in Lemma 11 are sharp at once. -/
theorem lemma11_attains {z : ℝ} (hz : 0 ≤ z) (ht : z ≤ 1/3) :
    ∃ s : Fin 3 → ℂ, (∀ i, z^2 + Complex.normSq (s i) = 1) ∧
      (∑ i, s i) = 0 ∧
      let k := key z (-1) 0 s
      (∀ j, k j = sz z/3) ∧ var3 k = 0 ∧
      (∑ j, k j) = sz z + 3/8*var3 k ∧ 1/2 + (∑ j, Real.sqrt (k j))/6 = win z := by
  let r := rad z
  let v := Real.sqrt 3
  let s : Fin 3 → ℂ := ![r, -(r:ℂ)/2+(v:ℂ)*r/2*Complex.I,
    -(r:ℂ)/2-(v:ℂ)*r/2*Complex.I]
  have rs : r^2 = 1-z^2 := Real.sq_sqrt (by nlinarith)
  have vs : v^2 = 3 := Real.sq_sqrt (by norm_num)
  have h (i) : z^2 + Complex.normSq (s i) = 1 := by
    fin_cases i <;> norm_num [s,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.div_re,
      Complex.div_im]
    · linarith only [rs]
    all_goals linear_combination r^2/4*vs + rs
  have e : ∑ i,s i = 0 := by simp [Fin.sum_univ_three,s];ring
  refine ⟨s,h,e,?_⟩
  intro k
  have p (j) : k j = sz z / 3 := by
    change key z (-1) 0 s j = _
    rw [key,e,add_zero,sub_zero,map_mul]
    norm_num [sz]
    linarith only [h j]
  have b : var3 k = 0 := by simp only [var3,Fin.sum_univ_three,p];ring
  refine ⟨p,b,?_,?_⟩
  · rw [b,Fin.sum_univ_three,p,p,p];ring
  · rw [Fin.sum_univ_three,p,p,p,win];ring

end
end Birrell.Lat

