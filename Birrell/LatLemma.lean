module

public import Birrell.LatOptimum
public import Birrell.ClassSigns

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}
local notation "Mat" => M d d
variable {ρ σ : Fin 4 → M d d} {P : M d d} {t : Fin 4 → ℝ} {q : ℝ}
variable {E F : Fin 3 → M d d} {D : Fin 4 → M d d}

private theorem two_values (v : Fin d → ℝ) (s : ∑ i, v i = 0)
    (n : Fintype.card {i // v i ≠ 0} ≤ 2) :
    (∑ i, |v i|)^2 = 2 * ∑ i, v i * v i := by
  classical
  let A := Finset.univ.filter fun i => v i ≠ 0
  have b : A.card ≤ 2 := by simpa [A,Fintype.card_subtype] using n
  have r (f : ℝ → ℝ) (e : f 0=0) : ∑ i, f (v i) = ∑ i ∈ A, f (v i) := by
    refine (Finset.sum_subset (Finset.subset_univ A) ?_).symm
    intro i _ h
    simp [A] at h
    rw [h,e]
  rw [r (fun x => |x|) (by simp),r (fun x => x*x) (by simp)]
  have k : ∑ i ∈ A, v i = 0 := (r id rfl).symm.trans s
  rcases b.eq_or_lt with h|h
  · obtain ⟨i,j,ne,w⟩ := Finset.card_eq_two.mp h
    rw [w,Finset.sum_pair ne] at k
    rw [w,Finset.sum_pair ne,Finset.sum_pair ne,show v i = -v j by linarith,abs_neg]
    nlinarith [sq_abs (v j)]
  rcases (show A.card ≤ 1 by omega).eq_or_lt with h|h
  · obtain ⟨i,w⟩ := Finset.card_eq_one.mp h
    simp [w] at k
    simp [w,k]
  · simp [Finset.card_eq_zero.mp (show A.card=0 by omega)]

theorem qubit_bias {A : M d d} (a : A.IsHermitian) (t : A.trace=0) (r : A.rank ≤ 2) :
    traceNorm A ^ 2 = 2*sqF A := by
  rw [a.rank_eq_card_non_zero_eigs] at r
  rw [spectral_rep a,spectral_trace] at t
  rw [sqF,hs,a.eq,spectral_rep a,spectral_traceNorm,spectral_mul,spectral_trace,Complex.ofReal_re]
  apply two_values _ _ r
  exact_mod_cast t

theorem part_herm (h : ∀ i, Density (σ i)) (j : Fin 3) : (part σ j).IsHermitian := by
  have w (i) : (σ i)ᴴ=σ i := (h i).1.isHermitian.eq
  change (part σ j)ᴴ=_
  fin_cases j <;> simp [part,walsh,conjTranspose_add,conjTranspose_sub,w]

theorem best_success (h : ∀ i, Density (σ i)) :
    IsGreatest {p : ℝ | ∃ E F : Fin 3 → M d d, (∀ j, BinaryEffects (E j) (F j)) ∧
      paperSuccess σ E F = p} (1/2 + (∑ j, traceNorm (part σ j))/6) := by
  have tr (i) : (withPrior σ i).trace = 1/4 := by
    rw [withPrior,trace_smul,(h i).2,smul_eq_mul,mul_one]
  have e (j) : walsh (withPrior σ) j = part σ j := by
    fin_cases j <;> simp [part,walsh,withPrior,smul_add,smul_sub]
  constructor
  · let S := fun j => Decode.Classify.signReflection (part σ j) (part_herm h j)
    have a j := Decode.Classify.sign_reflection (part_herm h j)
    have b j := reflection_effects (a j).1 (a j).2.1
    refine ⟨fun j => plusEffect (S j),fun j => plusEffect (-S j),fun j => (b j).1,?_⟩
    rw [paper_success_eq,binarySuccess,born_formula tr (fun j => (b j).1.2.2)]
    have z j : plusEffect (S j) - plusEffect (-S j) = S j := (b j).2
    have x j : S j * part σ j = CFC.abs (part σ j) := (a j).2.2
    unfold S at z x
    simp only [e,z,x,traceNorm]
  · rintro _ ⟨E,F,w,rfl⟩
    rw [paper_success_eq,binarySuccess,born_formula tr (fun j => (w j).2.2)]
    simp_rw [e]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun j _ => trace_le_traceNorm (part_herm h j) (w j).bounded) (by norm_num))

/-- Paper 2, Lemma 11 in the projected density matrices. The question
biases are the attainable trace norms with the prior included. -/
theorem lemma11 (h : Projected ρ P σ t q) {z : ℝ} {T : M d 2} (a : Axis P σ z T) :
    let β := fun j => traceNorm (part σ j)
    let k := fun j => (β j)^2
    (∑ j,k j) ≤ sz (min z (1/3)) + 3/8*var3 k ∧
    1/2 + (∑ j, β j)/6 ≤ win (min z (1/3)) ∧
    ∀ E F : Fin 3 → M d d, (∀ j, BinaryEffects (E j) (F j)) →
      paperSuccess σ E F ≤ win (min z (1/3)) := by
  intro β k
  have b (j) := part_herm h.normed j
  have e : k = fun j => 2*sqF (part σ j) := by
    funext j
    apply qubit_bias (b j)
    · fin_cases j <;> simp [part,walsh,trace_add,trace_sub,trace_smul,fun i => (h.normed i).2]
    · have u : P*part σ j=part σ j := by
        fin_cases j <;> simp [part,walsh,Matrix.mul_add,Matrix.mul_sub,h.inside]
      exact (show (part σ j).rank = (P*part σ j).rank by rw [u]).le.trans
        ((Matrix.rank_mul_le_left _ _).trans h.rank.le)
  have eq (j) : Real.sqrt (2*sqF (part σ j)) = β j := by
    rw [← show k j = _ from congrFun e j]
    change Real.sqrt ((traceNorm (part σ j))^2) = _
    rw [Real.sqrt_sq (show 0 ≤ traceNorm (part σ j) by
      rw [spectral_rep (b j),spectral_traceNorm]; positivity)]
  obtain ⟨w,y⟩ := geometry h a
  simp_rw [eq] at y
  exact ⟨by rw [e]; exact w,y,fun E F r =>
    ((best_success h.normed).2 (show paperSuccess σ E F ∈ _ from ⟨E,F,r,rfl⟩)).trans y⟩

end
end Birrell.Lat
