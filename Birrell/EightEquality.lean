module

public import Birrell.EightLottery

@[expose] public section
set_option autoImplicit false
namespace Birrell.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {D : ℕ} {M V a b c θ : ℝ} {w x f : Fin (D+1) → ℝ}

/-- If a rank lottery attains an affine bound with positive auxiliary
price, it spends the whole auxiliary budget and every active term lies
on the line. An unused sector needs no equality condition. -/
theorem equality_terms (ha : Admissible (uniform D) M V w x)
    (hb : 0 ≤ b) (hc : 0 < c)
    (h : ∀ i, 0 < w i → f i ≤ a+b*x i+c*missed (uniform D) i)
    (hs : (∑ i, w i*f i) = a+b*M+c*V) :
    (∑ i, w i*missed (uniform D) i) = V ∧
      ∀ i, 0 < w i → f i = a+b*x i+c*missed (uniform D) i := by
  obtain ⟨hw,_,hm,hv⟩ := ha
  let r := fun i => a+b*x i+c*missed (uniform D) i
  have g (i) (_ : i ∈ Finset.univ) : 0 ≤ w i*(r i-f i) := by
    rcases (hw.1 i).eq_or_lt with e|p
    · rw [← e,zero_mul]
    · exact mul_nonneg p.le (sub_nonneg.mpr (h i p))
  have t : (∑ i, w i*(r i-f i)) =
      a+b*(∑ i, w i*x i)+c*(∑ i, w i*missed (uniform D) i)-(a+b*M+c*V) := by
    simp only [r,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.sum_mul,hw.2,one_mul,hs]
    simp only [mul_left_comm (w _) b, mul_left_comm (w _) c,← Finset.mul_sum]
  have nn := Finset.sum_nonneg g
  have ub := mul_le_mul_of_nonneg_left hm hb
  have ev := mul_le_mul_of_nonneg_left hv hc.le
  have z : (∑ i, w i*(r i-f i)) = 0 := by linarith only [t,nn,ub,ev]
  refine ⟨mul_left_cancel₀ hc.ne' (by linarith only [t,z,ub,ev]),?_⟩
  intro i p
  have eq := (Finset.sum_eq_zero_iff_of_nonneg g).mp z i (Finset.mem_univ _)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left p.ne')).symm

/-- The two allowed ranks and a tight auxiliary budget fix every
weight. The index counts the number of dimensions added to the plane. -/
theorem weights_fixed (hD : 2 ≤ D) (hw : w ∈ weights (D+1)) (htv : θ = D*V/2)
    (hv : (∑ i, w i*missed (uniform D) i) = V)
    (supp : ∀ i, 0 < w i → i.val = 0 ∨ i.val = 2) :
    w 0 = 1-θ ∧ (∀ i, i.val = 2 → w i = θ) ∧
      (∀ i, i.val ≠ 0 → i.val ≠ 2 → w i = 0) := by
  let k : Fin (D+1) := ⟨2,by omega⟩
  have ne : k ≠ 0 := by simp [k,Fin.ext_iff]
  have z (i : Fin (D+1)) (u : i.val ≠ 0) (v : i.val ≠ 2) : w i = 0 := by
    rcases (hw.1 i).eq_or_lt with e|l
    · exact e.symm
    exact False.elim ((supp i l).elim u v)
  have expand (i : Fin (D+1)) : w i =
      (if i=0 then w 0 else 0)+(if i=k then w k else 0) := by
    by_cases l : i=0
    · simp [l,ne.symm]
    by_cases r : i=k
    · simp [r,ne]
    simp [l,r,z i (fun e => l (Fin.ext e)) (fun e => r (Fin.ext e))]
  have sum (f : Fin (D+1) → ℝ) : (∑ i, w i*f i) = w 0*f 0+w k*f k := by
    calc
      _ = ∑ i : Fin (D+1),
          ((if i=0 then w 0 else 0)+(if i=k then w k else 0))*f i :=
        Finset.sum_congr rfl fun i _ => congrArg (· * f i) (expand i)
      _ = _ := by simp [add_mul,ite_mul,Finset.sum_add_distrib]
  have total := sum fun _ => 1
  simp only [mul_one,hw.2] at total
  rw [sum,missed_zero,mul_zero,zero_add,uniform_missed] at hv
  have dn : (D:ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have u : w k = θ := by
    rw [htv,← hv]
    change w k = (D:ℝ)*(w k*((2:ℕ)/(D:ℝ)))/2
    push_cast
    field_simp
  exact ⟨by linarith only [u,total],fun i e => (congrArg w (show i=k from Fin.ext e)).trans u,z⟩

end
end Birrell.Eight
