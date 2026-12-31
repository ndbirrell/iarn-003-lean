module

public import Birrell.DecodeMargin
public import Birrell.DecodeWitness

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

theorem theorem1_family {e x y z : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (hw : x^2+y^2+z^2=1) :
    ∃ (ρ : Fin 4 → M 4 4) (P : M 4 4) (O : Fin 3 → M 4 4),
      (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank=2 ∧
      (∀ i, 1-(P*ρ i).trace.re=e) ∧ (∀ j, BinaryObservable (O j)) ∧
      (∑ j, (response (withPrior ρ) O j)^2) = S e ∧
      ∀ j, 0 ≤ response (withPrior ρ) O j ∧
        (response (withPrior ρ) O j)^2 = 4*(1-e)*e + (1-2*e)^2 * (![x,y,z] j)^2 := by
  obtain ⟨A,P,hn,hp,hr,hc,⟨V,he⟩,h⟩ := witness lo hi hw
  choose O hs using column_sign A
  have eq : response (withPrior (letters4 A)) O = bias A := by
    rw [letters4_prior]
    exact funext fun j => (hs j).optimal
  have ho : Ordered e 0 0 := ⟨lo,hi,le_rfl,le_rfl,lo,by linarith⟩
  obtain ⟨_,g,r⟩ := gram_bound (diag_weighted.mpr hn) ho he
  refine ⟨letters4 A,P,O,fun i => (letters4_pure hn i).1,hp,hr,
    fun i => by rw [hc];ring,fun j => (hs j).observable,?_⟩
  rw [eq]
  refine ⟨(sub_eq_zero.mp (g.mpr ⟨rfl,rfl⟩)).symm,fun j => ⟨bias_nn A j,?_⟩⟩
  have t := r j 0 j.succ (by fin_cases j <;> decide) (by fin_cases j <;> rfl)
  rw [h] at t
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,Real.sqrt_zero,
    mul_zero,abs_nonpos_iff] at t
  linarith

theorem theorem1_attained {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    ∃ (ρ : Fin 4 → M 4 4) (P : M 4 4) (O : Fin 3 → M 4 4),
      (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank=2 ∧
      (∀ i, 1-(P*ρ i).trace.re=e) ∧ (∀ j, BinaryObservable (O j)) ∧
      (∑ j, (response (withPrior ρ) O j)^2) = S e ∧
      (∑ j, response (withPrior ρ) O j)/3 = C e := by
  let t := Real.sqrt (1/3)
  have ht : t^2=1/3 := Real.sq_sqrt (by norm_num)
  obtain ⟨ρ,P,O,hρ,hp,hr,hc,hO,g,r⟩ := theorem1_family (x:=t) (y:=t) (z:=t) lo hi (by linarith)
  refine ⟨ρ,P,O,hρ,hp,hr,hc,hO,g,?_⟩
  have eq (j) : response (withPrior ρ) O j = C e := by
    obtain ⟨nn,sq⟩ := r j
    rw [show ![t,t,t] j = t by fin_cases j <;> rfl,ht] at sq
    have h := C_sq lo hi
    unfold S at h
    nlinarith [show 0 ≤ C e from Real.sqrt_nonneg _]
  simp_rw [eq]
  simp

end
end Birrell.Decode
