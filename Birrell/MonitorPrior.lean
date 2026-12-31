module

public import Birrell.MonitorBase

/-! Weighted tails and the least-likely prefix of an ordered prior.
The finite formulas include zero missed labels and an empty complement. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Monitor
noncomputable section
variable {D : ℕ}

/-- Decompose an increasing prior into nonnegative increments. -/
private theorem prior_differences {π : Fin D → ℝ} (hp : Prior π) :
    ∃ w : Fin D → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ j, (∑ i, if i ≤ j then w i else 0) = π j := by
  let prev (j : Fin D) := if h : 0 < j.val then π ⟨j.val - 1, by omega⟩ else 0
  let w (j : Fin D) := π j - prev j
  refine ⟨w,?_,?_⟩
  · intro i
    apply sub_nonneg.mpr
    unfold prev
    split
    · exact hp.2.1 (by change i.val - 1 ≤ i.val; omega)
    · exact (hp.1 i).le
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases h0 : 0 < j.val
    · let k : Fin D := ⟨j.val - 1, by omega⟩
      have hk : k < j := by change j.val - 1 < j.val; omega
      have cut (i : Fin D) : (if i ≤ j then w i else 0) =
          (if i ≤ k then w i else 0) + (if i = j then w j else 0) := by
        by_cases e : i = j
        · subst i; simp [not_le_of_gt hk]
        · have eq : i ≤ j ↔ i ≤ k := by change i.val ≤ j.val ↔ i.val ≤ j.val - 1; omega
          simp [e,eq]
      simp_rw [cut]
      rw [Finset.sum_add_distrib,ih k hk]
      have eq : w j = π j - π k := by simp [w,prev,h0,k]
      simp [eq]
    · have eq (i : Fin D) : i ≤ j ↔ i = j := by omega
      simp [eq,w,prev,h0]

/-- Summing the tail estimates against the increments of the prior. -/
theorem weight_tails {π f g : Fin D → ℝ} (hp : Prior π)
    (h : ∀ a : Fin D, (∑ j : Fin D, if a ≤ j then f j else 0) ≤
      ∑ j : Fin D, if a ≤ j then g j else 0) :
    (∑ j, π j * f j) ≤ ∑ j, π j * g j := by
  obtain ⟨w,hw,hs⟩ := prior_differences hp
  have e (F : Fin D → ℝ) : (∑ j, π j * F j) =
      ∑ a, w a * ∑ j, if a ≤ j then F j else 0 := by
    simp_rw [← hs, Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
    rw [Finset.sum_comm]
  rw [e f,e g]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hw a)

theorem uniform_prior (hD : 0 < D) : Prior (uniform D) := by
  refine ⟨fun j => by unfold uniform; positivity,fun _ _ _ => le_rfl,?_⟩
  have h : (D : ℝ) ≠ 0 := by positivity
  simp [uniform,h]

theorem uniform_missed (t : Fin (D+1)) : missed (uniform D) t = (t.val : ℝ) / D := by
  have hcard : (Finset.univ.filter (fun j : Fin D => j.val < t.val)).card = t.val := by
    conv_rhs => rw [← Fintype.card_fin t.val, ← Finset.card_univ]
    refine Finset.card_bij (fun i hi => (⟨i.val,(Finset.mem_filter.mp hi).2⟩ : Fin t.val))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro i hi j hj e
      exact Fin.ext (congrArg (fun a : Fin t.val => a.val) e)
    · intro j _
      exact ⟨⟨j.val,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩,rfl⟩
  rw [missed,← Finset.sum_filter]
  simp [uniform,hcard,div_eq_mul_inv]

theorem missed_le_uniform {π : Fin D → ℝ} (hp : Prior π) (t : Fin (D+1)) :
    missed π t ≤ missed (uniform D) t := by
  have hD : 0 < D := by
    by_contra! h
    have z : D = 0 := by omega
    subst D
    simpa using hp.2.2
  let I (j : Fin D) : ℝ := if j.val < t.val then 1 else 0
  have key (i j : Fin D) :
      I i * π i + I j * π j ≤ I i * π j + I j * π i := by
    unfold I
    split <;> split <;> simp [add_comm]
    all_goals first | exact hp.2.1 (show i ≤ j by omega) | exact hp.2.1 (show j ≤ i by omega)
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => key i j))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hp.2.2, mul_one] at tot
  have h : (D : ℝ) * (∑ i, I i * π i) ≤ ∑ i, I i := by linarith
  have eq (p : Fin D → ℝ) : missed p t = ∑ i, I i * p i := by
    simp [missed,I,ite_mul]
  rw [eq,eq]
  unfold uniform
  rw [← Finset.sum_mul,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  rwa [mul_comm]

theorem missed_pos {π : Fin D → ℝ} (hp : Prior π) {t : Fin (D+1)} (ht : t ≠ 0) :
    0 < missed π t := by
  have h0 : 0 < t.val := Nat.pos_of_ne_zero (fun he => ht (Fin.ext he))
  let j : Fin D := ⟨0,by omega⟩
  apply Finset.sum_pos'
  · intro i _
    split
    · exact (hp.1 i).le
    · exact le_rfl
  · exact ⟨j,Finset.mem_univ _,by rw [ite_eq_left (show j.val < t.val from h0)]; exact hp.1 j⟩

end
end Birrell.Monitor
