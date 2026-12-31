module

public import Birrell.EqualityFrame
public import Birrell.EqualityLabels
public import Birrell.EqualityRates
public import Birrell.TrineFrame

/-! Extract the distinguished letter and an optimal planar frame from
equality in the sign optimisation. Only the first parity survives. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped ComplexOrder
noncomputable section

private theorem parity_at_equality (e : Fin 3 → ℝ) (x : Fin 3 → Fin 4 → ℝ)
    (t w : ℝ) (s r : Fin 3 → ℝ) (he : ∀ j, e j = 1 ∨ e j = -1)
    (h₁ : (∑ j, s j) - w ≤ 9/2) (h₂ : t + (∑ j, r j) < 9/2)
    (hat : ∀ i, (∑ k, x k i) ≤ t/4) (haw : ∀ i, w/4 ≤ ∑ k, x k i)
    (hbs : ∀ j i, (∑ k, x k i) - 2*x j i ≤ s j/4)
    (hbr : ∀ j i, -r j/4 ≤ (∑ k, x k i) - 2*x j i)
    (eq : (∑ j, e j * walsh (x j) j) = 9/8) :
    (∑ j, s j) - w = 9/2 ∧ ∃ k, ∀ j, e j = if swapAnswer k j then 1 else -1 := by
  simp only [Fin.sum_univ_three] at h₁ h₂ hat haw hbs hbr eq ⊢
  rcases he 0 with h0|h0 <;> rcases he 1 with h1|h1 <;>
    rcases he 2 with h2|h2 <;> simp [h0,h1,h2,walsh] at eq
  · exfalso
    linarith only [eq, h₂, hat 0, hbr 0 1, hbr 1 2, hbr 2 3]
  · refine ⟨?_,3,?_⟩
    · linarith only [eq, h₁, hbs 2 0, hbs 1 1, hbs 0 2, haw 3]
    · intro j
      fin_cases j <;> simp [swapAnswer,h0,h1,h2]
  · refine ⟨?_,2,?_⟩
    · linarith only [eq, h₁, hbs 1 0, hbs 2 1, haw 2, hbs 0 3]
    · intro j
      fin_cases j <;> simp [swapAnswer,h0,h1,h2]
  · exfalso
    linarith only [eq, h₂, hbr 0 0, hat 1, hbr 2 2, hbr 1 3]
  · refine ⟨?_,1,?_⟩
    · linarith only [eq, h₁, hbs 0 0, haw 1, hbs 2 2, hbs 1 3]
    · intro j
      fin_cases j <;> simp [swapAnswer,h0,h1,h2]
  · exfalso
    linarith only [eq, h₂, hbr 1 0, hbr 2 1, hat 2, hbr 0 3]
  · exfalso
    linarith only [eq, h₂, hbr 2 0, hbr 1 1, hbr 0 2, hat 3]
  · refine ⟨?_,0,?_⟩
    · linarith only [eq, h₁, haw 0, hbs 0 1, hbs 1 2, hbs 2 3]
    · intro j
      fin_cases j <;> simp [swapAnswer,h0,h1,h2]

private theorem labels_at_equality {X : Fin 4 → M 3 3} (hx : ∀ i, (X i).PosSemidef)
    (ht : ∀ i, (X i).trace = 1/4) {P : Fin 3 → M 3 3}
    (hp : ∀ j, RayProjector (P j)) {e : Fin 3 → ℝ} (he : ∀ j, e j = 1 ∨ e j = -1)
    (eq : (∑ j, e j * (P j * walsh X j).trace.re) = 9/8) :
    (∃ Q, TrineFrame Q P) ∧ ∃ k, ∀ j, e j = if swapAnswer k j then 1 else -1 := by
  obtain ⟨a⟩ := ordered_qspec (frame_psd hp).isHermitian
  let b (j : Fin 3) := Classical.choice (ordered_qspec (cut_hermitian hp j))
  obtain ⟨h₁,h₂⟩ := frame_parities hp a b
  let x (j : Fin 3) (i : Fin 4) := (P j * X i).trace.re
  have sum (i : Fin 4) : (frameSum P * X i).trace.re = ∑ k, x k i := by
    rw [frameSum,Matrix.sum_mul,trace_sum,Complex.re_sum]
  have cut (j : Fin 3) (i : Fin 4) :
      (frameCut P j * X i).trace.re = (∑ k, x k i) - 2*x j i := by
    rw [frameCut,Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul,
      smul_eq_mul, Complex.sub_re,sum]
    simp [x, Complex.mul_re]
  have bounds (i : Fin 4) := a.expectation (hx i) (ht i)
  have cuts (j : Fin 3) (i : Fin 4) := (b j).expectation (hx i) (ht i)
  simp_rw [sum] at bounds
  simp_rw [cut] at cuts
  have link (j : Fin 3) : (P j * walsh X j).trace.re = walsh (x j) j := by
    fin_cases j <;> simp [walsh,x,Matrix.mul_add,Matrix.mul_sub,trace_add,trace_sub]
  simp_rw [link] at eq
  obtain ⟨attain,labels⟩ := parity_at_equality e x (a.d 0) (a.d 2)
    (fun j => (b j).d 0) (fun j => max (-(b j).d 2) 0) he h₁ h₂
    (fun i => (bounds i).2) (fun i => (bounds i).1) (fun j i => (cuts j i).2)
    (fun j i => le_trans (div_le_div_of_nonneg_right (by
      exact neg_le.mp (le_max_left _ _)) (by norm_num)) (cuts j i).1) eq
  obtain ⟨Q,hq,hs⟩ := equality_frame hp a b attain
  exact ⟨⟨Q,hq,hp,hs⟩,labels⟩

/-- Choose the distinguished letter by translating the input labels.
The auxiliary negative effects now have a common orthogonal direction. -/
theorem optimal_frame {ρ : Fin 4 → M 3 3} {E F : Fin 3 → M 3 3}
    (hρ : ∀ i, Density (ρ i)) (he : ∀ j, BinaryEffects (E j) (F j))
    (eq : paperSuccess ρ E F = 7/8) :
    ∃ (k : Fin 4) (Q : M 3 3) (P : Fin 3 → M 3 3),
      TrineFrame Q P ∧ rayBias P (ρ ∘ relabel k) = 9/2 := by
  obtain ⟨P,e,hp,hs,att⟩ := optimal_rays hρ he eq
  obtain ⟨⟨Q,g⟩,k,hk⟩ := labels_at_equality (fun i => (prior_density hρ i).1)
    (fun i => (prior_density hρ i).2) hp hs att
  refine ⟨k,Q,P,g,?_⟩
  have step (j : Fin 3) : (P j * walsh (ρ ∘ relabel k) j).trace.re =
      -4 * (e j * (P j * walsh (withPrior ρ) j).trace.re) := by
    rw [relabel_walsh, hk, prior_walsh, Matrix.mul_smul, trace_smul]
    split <;> norm_num [Matrix.mul_neg,trace_neg,Complex.mul_re] <;> ring
  unfold rayBias
  simp_rw [step]
  rw [← Finset.mul_sum, att]
  norm_num

end
end Birrell
