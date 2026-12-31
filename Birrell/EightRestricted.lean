module

public import Birrell.EightLottery

@[expose] public section
set_option autoImplicit false
namespace Birrell.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {γ M V θ y : ℝ}

/-- Without rank three, every non-plane rank costs at least two uniform
auxiliaries. Therefore at least 1-θ of the weight stays on the plane. -/
theorem plane_weight (hD : 2 ≤ D) (htv : θ = D*V/2)
    {w x : Fin (D+1) → ℝ} (ha : Admissible (uniform D) M V w x)
    (ho : ∀ i, i.val = 1 → w i = 0) :
    1-θ ≤ w 0 := by
  have dn : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  let c := 2/(D:ℝ)
  have step (i : Fin (D+1)) :
      w i*(c - if i=0 then c else 0) ≤ w i*missed (uniform D) i := by
    by_cases z : i=0
    · simp [z,missed_zero]
    by_cases o : i.val=1
    · simp [ho i o]
    have h : i.val ≠ 0 := fun h => z (Fin.ext h)
    rw [ite_eq_right z,sub_zero,uniform_missed]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ i.val)) dn.le)
      (ha.1.1 i)
  have l := (Finset.sum_le_sum (s := Finset.univ) fun i _ => step i).trans ha.2.2.2
  simp [mul_sub,mul_ite,Finset.sum_sub_distrib,← Finset.sum_mul,ha.1.2] at l
  have r : (1-w 0)*(2/(D:ℝ)) ≤ V := by rw [sub_mul,one_mul,sub_le_iff_le_add]; exact l
  rw [← mul_div_assoc,div_le_iff₀ dn] at r
  rw [htv]
  linarith only [r]

/-- At any admissible adjusted budget, the best lottery excluding rank
three uses the prescribed mix of ranks two and four. This fact does
not require the supporting-slope hypothesis of Theorem 8. -/
theorem restricted_maximum (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 ≤ γ)
    (ht : θ ∈ Set.Ico (0:ℝ) 1) (htv : θ = D*V/2)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hm : M = (1-θ)*y) :
    IsGreatest (noThreeScores d D γ M V) (twoValue d γ θ y) := by
  refine ⟨two_rank_mem dim hd hg ⟨ht.1,ht.2.le⟩ htv hy hm,?_⟩
  rintro _ ⟨w,x,ha,ho,rfl⟩
  have hw := plane_weight (by omega) htv ha ho
  obtain ⟨hweights,hx,hc,_⟩ := ha
  have le : x 0 ≤ y := by
    have c := (Finset.single_le_sum (f := fun i => w i*x i)
      (fun i _ => mul_nonneg (hweights.1 i) (hx i).1) (Finset.mem_univ 0)).trans hc
    rw [hm] at c
    exact le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right hw (hx 0).1).trans c) (sub_pos.mpr ht.2)
  let A := Phi (game d γ) 2 y
  have step (i : Fin (D+1)) :
      w i*Phi (game d γ) (d-D+i.val) (x i) ≤ w i*(1 - if i=0 then 1-A else 0) := by
    apply mul_le_mul_of_nonneg_left _ (hweights.1 i)
    by_cases e : i=0
    · subst i
      simpa [A,show d-D=2 by omega] using
        phi_mono (game d γ) (by decide : 0 < 2) (by omega) (hx 0).1 le
    · rw [ite_eq_right e,sub_zero]
      exact phi_le_one hg (by omega) (by omega) (hx i).1
  apply (Finset.sum_le_sum fun i _ => step i).trans
  simp [mul_sub,mul_ite,Finset.sum_sub_distrib,hweights.2]
  have h : A ≤ 1 := phi_le_one hg (by decide) (by omega) hy.1
  change 1 ≤ θ+(1-θ)*A + (w 0 - w 0 * A)
  linarith only [mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr h)]

end
end Birrell.Eight
