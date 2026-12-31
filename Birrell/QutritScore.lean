module

public import Birrell.QutritFrame
public import Birrell.QutritSigning

/-! Optimisation of each letter against a fixed triple of full reflections.
The four letters are allowed to be mixed. X already includes the prior 1/4. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section

/-- For any of the eight sign choices the four letters use the same
parity. The four bounds used in each row are in input order. -/
theorem parity_table (e : Fin 3 → ℝ) (x : Fin 3 → Fin 4 → ℝ)
    (t w : ℝ) (s r : Fin 3 → ℝ) (he : ∀ j, e j = 1 ∨ e j = -1)
    (h₁ : (∑ j, s j) - w ≤ 9/2) (h₂ : t + (∑ j, r j) < 9/2)
    (hat : ∀ i, (∑ k, x k i) ≤ t/4) (haw : ∀ i, w/4 ≤ ∑ k, x k i)
    (hbs : ∀ j i, (∑ k, x k i) - 2*x j i ≤ s j/4)
    (hbr : ∀ j i, -r j/4 ≤ (∑ k, x k i) - 2*x j i) :
    (∑ j, e j * walsh (x j) j) ≤ 9/8 := by
  simp only [Fin.sum_univ_three] at h₁ h₂ hat haw hbs hbr ⊢
  rcases he 0 with h0|h0 <;> rcases he 1 with h1|h1 <;>
    rcases he 2 with h2|h2 <;> simp [h0,h1,h2,walsh]
  · linarith only [h₂, hat 0, hbr 0 1, hbr 1 2, hbr 2 3]
  · linarith only [h₁, hbs 2 0, hbs 1 1, hbs 0 2, haw 3]
  · linarith only [h₁, hbs 1 0, hbs 2 1, haw 2, hbs 0 3]
  · linarith only [h₂, hbr 0 0, hat 1, hbr 2 2, hbr 1 3]
  · linarith only [h₁, hbs 0 0, haw 1, hbs 2 2, hbs 1 3]
  · linarith only [h₂, hbr 1 0, hbr 2 1, hat 2, hbr 0 3]
  · linarith only [h₂, hbr 2 0, hbr 1 1, hbr 0 2, hat 3]
  · linarith only [h₁, haw 0, hbs 0 1, hbs 1 2, hbs 2 3]

private theorem tr_product_nn {Y X : M 3 3} (hy : Y.PosSemidef) (hx : X.PosSemidef) :
    0 ≤ (Y*X).trace.re := by
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  rw [hb,star_eq_conjTranspose,← Matrix.mul_assoc,trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hy.mul_mul_conjTranspose_same B).trace_nonneg).1

theorem QSpec.expectation {Y X : M 3 3} (a : QSpec Y) (hx : X.PosSemidef)
    (ht : X.trace = 1/4) :
    a.d 2 / 4 ≤ (Y * X).trace.re ∧ (Y * X).trace.re ≤ a.d 0 / 4 := by
  have lo := tr_product_nn a.lower hx
  have hi := tr_product_nn a.upper hx
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
    smul_eq_mul, ht] at lo hi
  norm_num [Complex.mul_re] at lo hi
  constructor <;> linarith

theorem ray_score {X : Fin 4 → M 3 3} (hx : ∀ i, (X i).PosSemidef)
    (ht : ∀ i, (X i).trace = 1/4) {P : Fin 3 → M 3 3}
    (hp : ∀ j, RayProjector (P j)) {e : Fin 3 → ℝ} (he : ∀ j, e j = 1 ∨ e j = -1) :
    (∑ j, e j * (P j * walsh X j).trace.re) ≤ 9/8 := by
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
  simp_rw [link]
  apply parity_table e x (a.d 0) (a.d 2) (fun j => (b j).d 0)
    (fun j => max (-(b j).d 2) 0) he h₁ h₂ (fun i => (bounds i).2)
    (fun i => (bounds i).1) (fun j i => (cuts j i).2)
  intro j i
  exact le_trans (div_le_div_of_nonneg_right (by
    exact neg_le.mp (le_max_left _ _)) (by norm_num)) (cuts j i).1

/-- The identity term in each signed reflection drops out because the
corresponding signed mean is traceless. The projector term has factor two. -/
theorem full_score {X : Fin 4 → M 3 3} (hx : ∀ i, (X i).PosSemidef)
    (ht : ∀ i, (X i).trace = 1/4) {H : Fin 3 → M 3 3} (hh : ∀ j, Full (H j)) :
    1/2 + (∑ j, (H j * walsh X j).trace.re)/6 ≤ 7/8 := by
  choose v e h using fun j => full_column (hh j)
  let P (j : Fin 3) := v j * (v j)ᴴ
  have hp (j : Fin 3) : RayProjector (P j) := ⟨v j,(h j).2.1,rfl⟩
  have lim := ray_score hx ht hp (e := e) (fun j => (h j).1)
  have z (j : Fin 3) : (walsh X j).trace = 0 := by
    fin_cases j <;> simp [walsh,trace_add,trace_sub,ht]
  have pairing (j : Fin 3) :
      (H j * walsh X j).trace.re = 2 * (e j * (P j * walsh X j).trace.re) := by
    rw [(h j).2.2,Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      trace_smul,trace_sub,trace_smul,z]
    simp [P,Complex.mul_re]
    ring
  simp_rw [pairing]
  rw [← Finset.mul_sum]
  linarith

end
end Birrell
