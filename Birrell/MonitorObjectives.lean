module

public import Birrell.MonitorMix

/-! Value functions, feasible budgets, prices and error coefficients. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}

variable {G : Game d} {π : Fin D → ℝ}

/-- The game-only rank value. The constraint applies to the mean cost. -/
def rankScores (G : Game d) (k : ℕ) (x : ℝ) : Set ℝ :=
  {p | ∃ q, (q,p) ∈ rankPairs G k ∧ q ≤ x}

def Phi (G : Game d) (k : ℕ) (x : ℝ) := sSup (rankScores G k x)

/-- The monitor value. Both rates are averaged in the same record. -/
def monitorScores (G : Game d) (π : Fin D → ℝ) (M V : ℝ) : Set ℝ :=
  {p | ∃ m v, (m,v,p) ∈ observed G π ∧ m ≤ M ∧ v ≤ V}

def optimum (G : Game d) (π : Fin D → ℝ) (M V : ℝ) := sSup (monitorScores G π M V)

/-- Weight and budget choices in the statement of Theorem 1.
Index t corresponds to rank r+t, with r=d-D. -/
def Admissible (π : Fin D → ℝ) (M V : ℝ) (w x : Fin (D+1) → ℝ) : Prop :=
  w ∈ weights (D+1) ∧ (∀ t, x t ∈ Set.Icc (0:ℝ) 1) ∧
    (∑ t, w t * x t) ≤ M ∧ (∑ t, w t * missed π t) ≤ V

def envelope (G : Game d) (π : Fin D → ℝ) (M V : ℝ) : Set ℝ :=
  {p | ∃ w x, Admissible π M V w x ∧
    p = ∑ t : Fin (D+1), w t * Phi G (d-D+t.val) (x t)}

theorem missed_zero (π : Fin D → ℝ) : missed π 0 = 0 := by simp [missed]

theorem monitor_nonempty (G : Game d) (hd : D < d) (hp : Prior π)
    {M V : ℝ} (hM : 0 ≤ M) (hV : 0 ≤ V) : (monitorScores G π M V).Nonempty := by
  obtain ⟨p,h⟩ := rank_zero G (k := d-D) (by omega) (by omega)
  have he := tag_mem hd hp 0 h
  rw [tag,missed_zero] at he
  exact ⟨p,0,0,he,hM,hV⟩

theorem prior_monotone {τ : Fin D → ℝ} (hle : ∀ t, missed π t ≤ missed τ t)
    {M V : ℝ} : envelope G τ M V ⊆ envelope G π M V := by
  rintro p ⟨w,x,⟨hw,hx,hm,hv⟩,he⟩
  exact ⟨w,x,⟨hw,hx,hm,(Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (hle t) (hw.1 t)).trans hv⟩,he⟩

/-- Prices of individual ranks and the validity predicate used in Corollary 2. -/
def prices (G : Game d) (k : ℕ) (b : ℝ) : Set ℝ :=
  (fun x => Phi G k x - b*x) '' Set.Icc (0:ℝ) 1

def price (G : Game d) (k : ℕ) (b : ℝ) := sSup (prices G k b)

def Valid (G : Game d) (π : Fin D → ℝ) (a b c : ℝ) : Prop :=
  ∀ z ∈ observed G π, z.2.2 ≤ a + b*z.1 + c*z.2.1

def coefficients (G : Game d) (π : Fin D → ℝ) (a b : ℝ) : Set ℝ :=
  {c | 0 ≤ c ∧ Valid G π a b c}

/-- The strictly higher ranks only. -/
def ratios (G : Game d) (π : Fin D → ℝ) (a b : ℝ) : Set ℝ :=
  (fun t : Fin (D+1) => max (price G (d-D+t.val) b - a) 0 / missed π t) '' {t | t ≠ 0}

def sharp (G : Game d) (π : Fin D → ℝ) (a b : ℝ) := sSup (ratios G π a b)

theorem positive_D (hp : Prior π) : 0 < D := by
  by_contra! h
  have e : D = 0 := by omega
  subst D
  simpa using hp.2.2

theorem ratio_maximum (G : Game d) (hp : Prior π) (a b : ℝ) :
    IsGreatest (ratios G π a b) (sharp G π a b) := by
  let t : Fin (D+1) := ⟨1,by have := positive_D hp; omega⟩
  have h : (ratios G π a b).Nonempty :=
    ⟨_, t, by simp [t],rfl⟩
  have hf : (ratios G π a b).Finite := (Set.toFinite _).image _
  obtain ⟨c,cm,mx⟩ := hf.isCompact.exists_isMaxOn h continuous_id.continuousOn
  have hc : IsGreatest (ratios G π a b) c := ⟨cm,fun _ hm => mx hm⟩
  rwa [sharp,hc.csSup_eq]

theorem sharp_nonneg (G : Game d) (hp : Prior π) (a b : ℝ) :
    0 ≤ sharp G π a b := by
  obtain ⟨t,ht,he⟩ := (ratio_maximum G hp a b).1
  rw [← he]
  exact div_nonneg (le_max_right _ _) (missed_pos hp ht).le

end
end Birrell.Monitor
