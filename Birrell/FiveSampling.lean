module

public import Birrell.FiveRank

@[expose] public section
set_option autoImplicit false
namespace Birrell.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}

/-- A receiver first measures three internal outcomes and then names one of
the four inputs using a stochastic matrix. Zero effects allow fewer outcomes. -/
def process (H : Fin 3 → M d d) (w : Fin 3 → Fin 4 → ℝ) (i : Fin 4) :=
  ∑ j, (w j i : ℂ) • H j

def Simulated (L : Fin 4 → M d d) : Prop :=
  ∃ (H : Fin 3 → M d d) (w : Fin 3 → Fin 4 → ℝ),
    (∀ j, (H j).PosSemidef) ∧ (∑ j, H j) = 1 ∧
    (∀ j i, 0 ≤ w j i) ∧ (∀ j, ∑ i, w j i = 1) ∧ L = process H w

abbrev Assignment := Fin 3 → Fin 4

def name (g : Assignment) (j : Fin 3) (i : Fin 4) : ℝ :=
  if g j = i then 1 else 0

theorem deterministic (H : Fin 3 → M d d) (g : Assignment) (i : Fin 4) :
    process H (name g) i = ∑ j, if g j = i then H j else 0 := by
  apply Finset.sum_congr rfl
  intro j _
  simp only [name]
  split <;> simp

theorem process_null {H : Fin 3 → M d d} (pos : ∀ j, (H j).PosSemidef)
    (total : ∑ j, H j = 1) (g : Assignment) : NullExclusion (process H (name g)) := by
  refine ⟨fun i => ?_,?_,?_⟩
  · rw [deterministic,← Matrix.nonneg_iff_posSemidef]
    exact Finset.sum_nonneg fun j _ => by split; exact (pos j).nonneg; exact le_rfl
  · simp_rw [deterministic]
    rw [Finset.sum_comm]
    simpa using total
  · have ns : ¬ Function.Surjective g := by
      intro h
      have u := Fintype.card_le_of_surjective g h
      simp at u
    unfold Function.Surjective at ns
    push Not at ns
    obtain ⟨i,hi⟩ := ns
    exact ⟨i,by simp [deterministic,hi]⟩

/-- Conversely, a POVM with one zero effect is already simulated by
naming the three other labels deterministically. -/
theorem simulated_of_null {L : Fin 4 → M d d} (hl : NullExclusion L) : Simulated L := by
  obtain ⟨hp,hs,k,hz⟩ := hl
  refine ⟨fun j => L (k.succAbove j),name k.succAbove,fun _ => hp _,?_,?_,?_,?_⟩
  · rw [Fin.sum_univ_succAbove L k,hz,zero_add] at hs
    exact hs
  · intro j i
    unfold name
    split <;> norm_num
  · intro j; simp [name]
  · funext i
    rw [deterministic]
    have eq := Fin.sum_univ_succAbove (fun l : Fin 4 => if l = i then L l else 0) k
    simpa [hz] using eq

def lottery (w : Fin 3 → Fin 4 → ℝ) (x : Assignment) := ∏ j, w j (x j)

theorem lottery_total {w : Fin 3 → Fin 4 → ℝ} (hw : ∀ j, ∑ i, w j i = 1) :
    ∑ x, lottery w x = 1 := by
  unfold lottery
  rw [← Fintype.prod_sum (κ := fun _ => Fin 4) w]
  simp [hw]

theorem lottery_marginal {w : Fin 3 → Fin 4 → ℝ} (hw : ∀ j, ∑ i, w j i = 1)
    (k : Fin 3) (i : Fin 4) : ∑ x, lottery w x * name x k i = w k i := by
  let f := fun (j : Fin 3) (a : Fin 4) =>
    w j a * if j=k then (if a=i then 1 else 0) else 1
  have eq (x : Assignment) : (∏ j, f j (x j)) = lottery w x * name x k i := by
    unfold f
    rw [Finset.prod_mul_distrib]
    simp [lottery,name]
  simp_rw [← eq]
  rw [← Fintype.prod_sum (κ := fun _ => Fin 4) f,Finset.prod_eq_single k]
  · simp [f]
  · intro j _ hj; simp [f,hj,hw]
  · simp

theorem loss_process (ρ : Fin 4 → M d d) (H : Fin 3 → M d d)
    (w : Fin 3 → Fin 4 → ℝ) :
    matchLoss ρ (process H w) = ∑ i, ∑ j, w j i * (H j * ρ i).trace.re := by
  simp [matchLoss,process,Matrix.sum_mul,trace_sum,trace_smul,
    Complex.re_sum,Complex.mul_re]

/-- Presampling one name for each possible outcome preserves the loss in
expectation, without changing any preparation or either monitor error. -/
theorem Simulated.presample {L : Fin 4 → M d d} (hl : Simulated L) :
    ∃ (p : Assignment → ℝ) (R : Assignment → Fin 4 → M d d),
      (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ (∀ x, NullExclusion (R x)) ∧
      ∀ ρ, matchLoss ρ L = ∑ x, p x * matchLoss ρ (R x) := by
  obtain ⟨H,w,hp,ht,hn,hw,rfl⟩ := hl
  refine ⟨lottery w,fun x => process H (name x),fun x =>
    Finset.prod_nonneg fun j _ => hn j _,lottery_total hw,process_null hp ht,?_⟩
  intro ρ
  simp_rw [loss_process,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  simp only [← mul_assoc,← Finset.sum_mul,lottery_marginal hw]

end
end Birrell.Five
