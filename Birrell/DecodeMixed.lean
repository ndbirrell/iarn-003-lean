module

public import Birrell.DecodePure
public import Birrell.MixedRefinement

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

variable {P : Matrix ι ι ℂ} {O : Fin 3 → Matrix ι ι ℂ}
    {ρ : Fin 4 → Matrix ι ι ℂ}

omit [DecidableEq ι] in
theorem margin_average {α : Type} [Fintype α] {v : α → ℝ} {A : α → Matrix ι (Fin 4) ℂ}
    (hv : ∑ x, v x = 1)
    (mix : ∀ i, withPrior ρ i = ∑ x, (v x : ℂ) • pureLetters (A x) i)
    (P : Mat) (O : Fin 3 → Mat) (e : ℝ) (u : Fin 3 → ℝ) :
    margin e u (response (withPrior ρ) O) (projectorCost P (meanState ρ)) =
      ∑ x, v x * margin e u (response (pureLetters (A x)) O) (projectorCost P (A x*(A x)ᴴ)) := by
  have avg (j) : response (withPrior ρ) O j = ∑ x, v x * response (pureLetters (A x)) O j := by
    have z : walsh (withPrior ρ) j = ∑ x, (v x : ℂ) • walsh (pureLetters (A x)) j := by
      fin_cases j <;> simp [walsh,mix,smul_add,smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp [response,z,Matrix.mul_sum,Matrix.mul_smul,trace_sum,Complex.re_sum]
  rw [refinement_cost hv mix]
  have const (b : ℝ) : b = ∑ x, v x * b := by rw [← Finset.sum_mul,hv,one_mul]
  unfold margin
  simp only [Fin.sum_univ_three,avg]
  conv_lhs =>
    lhs
    lhs
    rw [const (S e + (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2))]
  conv_lhs =>
    rhs
    rhs
    rhs
    rw [const e]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem mixed_margin {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (hp : IsStarProjection P) (hr : P.rank ≤ 2)
    (hO : ∀ j, BinaryObservable (O j)) (hρ : ∀ i, Density (ρ i)) (u : Fin 3 → ℝ) :
    0 ≤ margin e u (response (withPrior ρ) O) (projectorCost P (meanState ρ)) ∧
    (e < 1/2 → u = (fun _ => C e) →
      margin e u (response (withPrior ρ) O) (projectorCost P (meanState ρ)) = 0 →
      ∃ A, WeightedFour A ∧ (∀ i, withPrior ρ i = pureLetters A i) ∧ Shape e P A) := by
  choose w X sp using fun i => density_spectrum (hρ i)
  let v (x : Fin 4 → ι) := ∏ i, w i (x i)
  let A (x : Fin 4 → ι) : Matrix ι (Fin 4) ℂ := of fun a i => X i a (x i)
  have hw (i : Fin 4) := (sp i).2.1
  have hv : ∑ x, v x = 1 := draw_total w hw
  have ha (x) : WeightedFour (A x) := fun i => (sp i).2.2.1 (x i)
  have mix (i) : withPrior ρ i = ∑ x, (v x : ℂ) • pureLetters (A x) i := by
    ext a b : 2
    rw [withPrior, (sp i).2.2.2 a b, Matrix.sum_apply]
    exact (draw_marginal w hw i (fun k => X i a k * star (X i b k))).symm
  rw [margin_average hv mix]
  have pp (x) := pure_margin lo hi hp hr hO u (ha x)
  have nn (x) (_ : x ∈ Finset.univ) := mul_nonneg
    (show 0 ≤ v x from Finset.prod_nonneg fun i _ => (sp i).1 (x i)) (pp x).1
  refine ⟨Finset.sum_nonneg nn,?_⟩
  intro lt hu hz
  have same (x) (nx : v x ≠ 0) := (pp x).2 lt hu
    ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nn).mp hz x (Finset.mem_univ _))).resolve_left nx)
  obtain ⟨x,_,nx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ x,v x ≠ 0 by rw [hv];norm_num)
  refine ⟨A x,ha x,fun i => ?_,(same x nx).2⟩
  rw [mix]
  have eq (y) (ny : v y ≠ 0) : pureLetters (A y) i = pureLetters (A x) i := by
    let z := Function.update x i (y i)
    have nz : v z ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      by_cases h : k=i
      · subst k
        simpa [z] using (Finset.prod_ne_zero_iff.mp ny i hk)
      · simpa [z,h] using (Finset.prod_ne_zero_iff.mp nx k hk)
    have m := (same z nz).1.trans (same x nx).1.symm
    rw [← pure_mean,← pure_mean,Finset.sum_mul,Finset.sum_mul,← sub_eq_zero,← Finset.sum_sub_distrib,
      Finset.sum_eq_single i] at m
    · rw [show pureLetters (A y) i = pureLetters (A z) i by ext a b : 2; simp [pureLetters,A,z]]
      exact pinned lt hp (same z nz).2 (same x nx).2 i (sub_eq_zero.mp m)
    · intro k _ h
      simp [pureLetters,A,z,h]
    · simp
  calc
    _ = ∑ y, (v y : ℂ) • pureLetters (A x) i := Finset.sum_congr rfl fun y _ => by
      by_cases ny : v y = 0
      · simp [ny]
      · rw [eq y ny]
    _ = _ := by rw [← Finset.sum_smul,← Complex.ofReal_sum,hv];simp

end
end Birrell.Decode
