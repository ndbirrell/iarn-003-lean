module

public import Birrell.SixEnvelope

@[expose] public section
set_option autoImplicit false
namespace Birrell.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D : ℕ} {π : Fin D → ℝ} {γ V : ℝ}

/-- Theorem 1 at zero alarms with rank three removed. All higher ranks
are still allowed. The index t counts the extra dimensions after rank two. -/
def withoutThree (d : ℕ) (γ : ℝ) (π : Fin D → ℝ) (V : ℝ) : Set ℝ :=
  {s | ∃ w x, Admissible π 0 V w x ∧ (∀ t, t.val = 1 → w t = 0) ∧
    s = ∑ t : Fin (D+1), w t * Phi (game d γ) (d-D+t.val) (x t)}

theorem four_at_zero (hd : 4 ≤ d) (hg : 0 ≤ γ) :
    Phi (game d γ) 4 0 = 1 := by
  have h := rank_maximum (game d γ) (by decide : 0 < 4) hd (x := 0) le_rfl
  obtain ⟨q,hq,_⟩ := h.1
  exact le_antisymm (rank_le_one hg hq)
    (h.2 ⟨0,subset_convexHull ℝ _ (four_point γ hd),le_rfl⟩)

theorem two_rank_feasible (dim : d = D+2) (π : Fin D → ℝ) (hD : 2 ≤ D)
    (hg : 0 ≤ γ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hc : t*(low π hD+nextPr π hD) ≤ V) :
    blend (Phi (game d γ) 2 0) 1 t ∈ withoutThree d γ π V := by
  let k : Fin (D+1) := ⟨2,by omega⟩
  let w := fun i : Fin (D+1) =>
    (if i=0 then 1-t else 0) + (if i=k then t else 0)
  have step (x : Fin (D+1) → ℝ) :
      (∑ i, w i*x i) = (1-t)*x 0 + t*x k := by
    simp [w,add_mul,ite_mul,Finset.sum_add_distrib]
  have hw : w ∈ weights (D+1) := by
    refine ⟨fun i => ?_,by simp [w,Finset.sum_add_distrib]⟩
    unfold w
    exact add_nonneg (ite_nonneg (sub_nonneg.mpr ht.2) le_rfl) (ite_nonneg ht.1 le_rfl)
  refine ⟨w,fun _ => 0,⟨hw,fun _ => ⟨le_rfl,zero_le_one⟩,by simp,?_⟩,?_,?_⟩
  · rw [step,missed_zero,missed_two π hD (t := k) rfl,mul_zero,zero_add]
    exact hc
  · intro i hi
    have a : i ≠ 0 := by
      intro e
      simp [e] at hi
    have b : i ≠ k := by
      intro e
      simp [e,k] at hi
    simp [w,a,b]
  · rw [step,show d-D=2 by omega]
    change blend _ _ _ = (1-t)*Phi (game d γ) 2 0 + t*Phi (game d γ) 4 0
    rw [four_at_zero (by omega) hg,blend]

/-- Any restricted lottery is dominated by moving the weight of every
rank above two to rank four, using no additional auxiliary budget. -/
theorem delete_maximum (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D)
    (hg : 0 ≤ γ) (hv : 0 ≤ V) :
    IsGreatest (withoutThree d γ π V)
      (skipValue (Phi (game d γ) 2 0) (low π hD) (nextPr π hD) V) := by
  obtain ⟨p,q,_⟩ := first_pair hp hD
  have a := (zero_plane_bounds (d := d) (by omega) hg).2
  have best := skip_maximum (le_trans a.le (by norm_num : (7:ℝ)/8 ≤ 1)) p q hv
  obtain ⟨t,ht,hc,e⟩ := best.1
  refine ⟨e.symm ▸ two_rank_feasible dim π hD hg ht hc,?_⟩
  rintro _ ⟨w,x,⟨hw,hx,hc,he⟩,ho,rfl⟩
  let u := 1-w 0
  have hu : u ∈ Set.Icc (0:ℝ) 1 := by
    have l := (Finset.single_le_sum (f := w) (fun i _ => hw.1 i) (Finset.mem_univ 0)).trans_eq hw.2
    exact ⟨sub_nonneg.mpr l,sub_le_self 1 (hw.1 _)⟩
  let c := low π hD + nextPr π hD
  have cost : u*c ≤ V := by
    have h (i : Fin (D+1)) : w i*(c - if i=0 then c else 0) ≤ w i*missed π i := by
      by_cases z : i=0
      · simp [z,missed_zero]
      by_cases o : i.val=1
      · simp [ho i o]
      rw [ite_eq_right z,sub_zero]
      have pos : i.val ≠ 0 := by
        intro hi
        exact z (Fin.ext hi)
      exact mul_le_mul_of_nonneg_left (missed_many hp hD (by omega)) (hw.1 i)
    have l := (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans he
    simp [mul_sub,mul_ite,Finset.sum_sub_distrib,← Finset.sum_mul,hw.2] at l
    simpa [u,sub_mul] using l
  apply le_trans _ (best.2 ⟨u,hu,cost,rfl⟩)
  let A := Phi (game d γ) 2 0
  have s (i : Fin (D+1)) :
      w i*Phi (game d γ) (d-D+i.val) (x i) ≤ w i*(1 - if i=0 then 1-A else 0) := by
    rcases (hw.1 i).eq_or_lt with z|l
    · simp [← z]
    apply mul_le_mul_of_nonneg_left _ l.le
    by_cases eq : i=0
    · subst i
      have h := (Finset.single_le_sum (f := fun j => w j*x j)
        (fun j _ => mul_nonneg (hw.1 j) (hx j).1) (Finset.mem_univ 0)).trans hc
      have e0 := le_antisymm (nonpos_of_mul_nonpos_right h l) (hx 0).1
      simp [e0,show d-D=2 by omega,A]
    · rw [ite_eq_right eq,sub_zero]
      obtain ⟨z,hz,_⟩ := (rank_maximum (game d γ) (k := d-D+i.val)
        (by omega) (by omega) (hx i).1).1
      exact rank_le_one hg hz
  apply (Finset.sum_le_sum fun i _ => s i).trans_eq
  simp [mul_sub,mul_ite,Finset.sum_sub_distrib,hw.2,blend,u,A]
  ring

end
end Birrell.Six
