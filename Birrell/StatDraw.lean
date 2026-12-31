module

public import Birrell.StatSample

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal MeasureTheory Filter
noncomputable section
variable {n : ℕ} {P : Plan n}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℋ : MeasurableSpace Ω}

/-- Class membership is fixed in advance. For example, the auxiliary
branches have zero-based indices 3 and (if present) 5. -/
def classMass (P : Plan n) (aux : Branch n → Bool) (j : Branch n) :=
  ∑ k, if aux k = aux j then P.freq k else 0

theorem class_positive (v : P.Valid) (aux : Branch n → Bool) (j : Branch n) :
    0 < classMass P aux j := by
  apply Finset.sum_pos'
  · intro i _
    exact ite_nonneg (v.1 i).le le_rfl
  · exact ⟨j,Finset.mem_univ _,by simpa using v.1 j⟩

/-- L letters and Q settings on this branch, both uniform. The
class precedes the letter and the branch follows handoff. -/
def draw (P : Plan n) (aux : Branch n → Bool) (j : Branch n) (L Q : ℕ) :=
  classMass P aux j / L * (P.freq j / classMass P aux j) / Q

theorem draw_sum (v : P.Valid) (aux : Branch n → Bool) (j : Branch n)
    {L Q : ℕ} (hl : 0 < L) (hq : 0 < Q) (f : Fin L × Fin Q → ℝ) :
    (∑ i, draw P aux j L Q * f i) = P.freq j * ((∑ i, f i) / L / Q) := by
  rw [← Finset.mul_sum]
  have c := class_positive v aux j
  unfold draw
  field_simp

theorem draw_total (v : P.Valid) (aux : Branch n → Bool) (j : Branch n)
    {L Q : ℕ} (hl : 0 < L) (hq : 0 < Q) :
    (∑ _ : Fin L × Fin Q, draw P aux j L Q) = P.freq j := by
  have e := draw_sum v aux j hl hq (fun _ => 1)
  simp only [mul_one,Finset.sum_const, Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul] at e ⊢
  rw [e]
  field_simp

omit [IsProbabilityMeasure μ] in
/-- The fine-grained model specifies the joint masses for every
letter/setting pair conditional on the history and seed. The pieces
partition the actual branch and its recorded loss, including invalids. -/
theorem sample_of_draws {J : Ω → Branch n} {X : Ω → ℝ}
    (v : P.Valid) (aux : Branch n → Bool) (L : Bool → ℕ) (Q : Branch n → ℕ)
    (hl : ∀ c, 0 < L c) (hq : ∀ j, 0 < Q j)
    (piece q : (j : Branch n) → (Fin (L (aux j)) × Fin (Q j)) → Ω → ℝ)
    (splitTag : ∀ j, tag J j = ∑ i, piece j i)
    (it : ∀ j i, Integrable (piece j i) μ)
    (ix : ∀ j i, Integrable (piece j i * X) μ)
    (fresh : ∀ j i, μ[piece j i | ℋ] =ᵐ[μ] fun _ => draw P aux j (L (aux j)) (Q j))
    (outcome : ∀ j i, μ[piece j i * X | ℋ] =ᵐ[μ]
      fun ω => draw P aux j (L (aux j)) (Q j) * q j i ω) :
    Sample μ ℋ P J X (fun j ω => (∑ i, q j i ω) / L (aux j) / Q j) where
  itag j := by rw [splitTag]; exact integrable_finsetSum' _ fun i _ => it j i
  iloss j := by rw [splitTag,Finset.sum_mul]; exact integrable_finsetSum' _ fun i _ => ix j i
  prob j := by
    rw [splitTag]
    refine (condExp_finsetSum (fun i _ => it j i) ℋ).trans ?_
    filter_upwards [ae_all_iff.mpr (fresh j)] with ω h
    rw [Finset.sum_apply]
    exact (Finset.sum_congr rfl (fun i _ => h i)).trans (draw_total v aux j (hl _) (hq j))
  mean j := by
    rw [splitTag,Finset.sum_mul]
    refine (condExp_finsetSum (fun i _ => ix j i) ℋ).trans ?_
    filter_upwards [ae_all_iff.mpr (outcome j)] with ω h
    rw [Finset.sum_apply]
    exact (Finset.sum_congr rfl (fun i _ => h i)).trans
      (draw_sum v aux j (hl _) (hq j) (fun i => q j i ω))

end
end Birrell.Stat
