module

public import Birrell.CalPaths

@[expose] public section
set_option autoImplicit false
namespace Birrell.Stat
open Cal
noncomputable section

set_option maxHeartbeats 1600000

/-! Appendix G. Correction for paths crossing an upper boundary and
ending well below it. The one-step factors and probabilities may be
arbitrary, subject to positivity and normalisation. -/

variable {ι : Type} [Fintype ι] {r g : ι → ℝ} {N : ℕ} {a H : ℝ}

/-- Terminal probability, including paths that crossed earlier. -/
def terminalCDF (r g : ι → ℝ) (b : ℝ) (N : ℕ) :=
  ∑ x : Fin N → ι, if (∏ i, g (x i)) ≤ b then pathMass r x else 0

omit [Fintype ι] in
private theorem noCross_cons (j : ι) (x : Fin N → ι) (hg : 0 < g j) (hh : 1 < H) :
    NoCross g H (Fin.cons j x : Fin (N+1) → ι) ↔ NoCross g (H / g j) x := by
  have shift (k : ℕ) :
      (∏ i : Fin (N+1), if i.val < k+1 then g ((Fin.cons j x : Fin (N+1) → ι) i) else 1)
      = g j * (∏ i : Fin N, if i.val < k then g (x i) else 1) := by
    simp [Fin.prod_univ_succ]
  constructor
  · intro h k hk
    rw [lt_div_iff₀ hg,mul_comm,← shift]
    exact h (k+1) (Nat.succ_le_succ hk)
  · rintro h (_ | k) hk
    · simpa using hh
    · rw [shift,mul_comm,← lt_div_iff₀ hg]
      exact h k (Nat.le_of_succ_le_succ hk)

/-- After the first step the remaining crossing boundary is H/g j. -/
theorem miss_step (r : ι → ℝ) (hg : ∀ j, 0 < g j) (hh : 1 < H) (N : ℕ) :
    miss r g H (N+1) = ∑ j, r j * miss r g (H / g j) N := by
  classical
  unfold miss
  rw [← (Fin.consEquiv (fun _ : Fin (N+1) => ι)).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.consEquiv_apply,noCross_cons j x (hg j) hh]
  simp [pathMass,Fin.prod_univ_succ,mul_ite]

theorem terminal_step (r : ι → ℝ) (hg : ∀ j, 0 < g j) (H a : ℝ) (N : ℕ) :
    terminalCDF r g (H*a) (N+1) = ∑ j, r j * terminalCDF r g (H/g j*a) N := by
  unfold terminalCDF
  rw [← (Fin.consEquiv (fun _ : Fin (N+1) => ι)).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum,div_mul_eq_mul_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.consEquiv_apply,le_div_iff₀ (hg j),mul_comm _ (g j)]
  simp [pathMass,Fin.prod_univ_succ,mul_ite]

private theorem missed_at_zero (r g : ι → ℝ) (hh : 1 < H) : miss r g H 0 = 1 := by
  classical
  simp [miss,NoCross,pathMass,hh]

private theorem already_crossed (r g : ι → ℝ) (hh : H ≤ 1) (N : ℕ) : miss r g H N = 0 := by
  classical
  have never (x : Fin N → ι) : ¬NoCross g H x := by
    intro h
    exact hh.not_gt (by simpa using h 0 (Nat.zero_le _))
  simp [miss,never]

/-- Shortening the horizon can only increase the probability of a miss. -/
theorem miss_antitone (hr : ∀ j, 0 ≤ r j) (one : ∑ j, r j = 1) (hg : ∀ j, 0 < g j)
    (H : ℝ) : Antitone (miss r g H) := by
  apply antitone_nat_of_succ_le
  intro N
  induction N generalizing H with
  | zero =>
    rcases lt_or_ge 1 H with hh | hh
    · rw [missed_at_zero r g hh]
      exact (miss_prob hr one g _ _).2
    · rw [already_crossed r g hh,already_crossed r g hh]
  | succ N ih =>
    rcases lt_or_ge 1 H with hh | hh
    · rw [miss_step r hg hh,miss_step r hg hh]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _) (hr j)
    · rw [already_crossed r g hh,already_crossed r g hh]

/-- After crossing, a terminal product below H*a forces the remaining
relative product down to at most a. Apply Markov to the reciprocal square. -/
theorem terminal_after_crossing (hr : ∀ j, 0 ≤ r j) (hg : ∀ j, 0 < g j)
    (hh : H ≤ 1) (ha : 0 ≤ a) (N : ℕ) :
    terminalCDF r g (H*a) N ≤ a^2 * (∑ j, r j * (g j)⁻¹ ^ 2)^N := by
  let u := fun j => r j * (g j)⁻¹ ^ 2
  have eq (x : Fin N → ι) :
      pathMass u x = pathMass r x * (∏ i, g (x i))⁻¹ ^ 2 := by
    simp [pathMass,u,Finset.prod_mul_distrib,Finset.prod_pow]
  change _ ≤ a^2 * (∑ j, u j)^N
  rw [← path_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have nr : 0 ≤ pathMass r x := Finset.prod_nonneg fun i _ => hr (x i)
  have pos : 0 < ∏ i, g (x i) := Finset.prod_pos fun i _ => hg (x i)
  rw [eq,mul_left_comm,← mul_pow,← div_eq_mul_inv]
  split
  · rename_i h
    have k := (one_le_div pos).mpr (h.trans (mul_le_of_le_one_left ha hh))
    exact le_mul_of_one_le_right nr (one_le_pow₀ k)
  · positivity

/-- Stopping correction in the lower bound of Appendix G. Induction
consumes one factor at a time until the first crossing. The remaining
moment exponent is at most N, so the same correction covers every
possible crossing time, without a union bound over those times. -/
theorem terminal_le_miss_add (hr : ∀ j, 0 ≤ r j) (one : ∑ j, r j = 1)
    (hg : ∀ j, 0 < g j) (ha : 0 ≤ a) (H : ℝ) (N : ℕ) :
    terminalCDF r g (H*a) N ≤
      miss r g H N + a^2 * (max 1 (∑ j, r j * (g j)⁻¹ ^ 2))^N := by
  let K := max 1 (∑ j, r j * (g j)⁻¹ ^ 2)
  have k : 1 ≤ K := le_max_left _ _
  have kp : 0 < K := lt_of_lt_of_le zero_lt_one k
  have after (H : ℝ) (hh : H ≤ 1) (n : ℕ) :
      terminalCDF r g (H*a) n ≤ miss r g H n + a^2*K^n := by
    rw [already_crossed r g hh,zero_add]
    refine (terminal_after_crossing hr hg hh ha n).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hr j) (sq_nonneg _)) (le_max_right _ _) n
  change _ ≤ miss r g H N + a^2*K^N
  induction N generalizing H with
  | zero =>
    rcases lt_or_ge 1 H with hh | hh
    · rw [missed_at_zero r g hh]
      have nn : 0 ≤ a^2 * K^0 := by positivity
      refine le_add_of_le_of_nonneg ?_ nn
      simp [terminalCDF,pathMass]
      split <;> norm_num
    · exact after H hh 0
  | succ N ih =>
    rcases lt_or_ge 1 H with hh | hh
    · rw [terminal_step r hg,miss_step r hg hh]
      refine (Finset.sum_le_sum (s:=Finset.univ)
        (fun j _ => mul_le_mul_of_nonneg_left (ih (H / g j)) (hr j))).trans ?_
      simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,one,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ k (Nat.le_succ _)) (sq_nonneg _))
    · exact after H hh (N+1)

/-- The terminal lower bound less the correction applies at every
shorter horizon of the same fixed test. -/
theorem short_run_lower (hr : ∀ j, 0 ≤ r j) (one : ∑ j, r j = 1)
    (hg : ∀ j, 0 < g j) (ha : 0 ≤ a) (H : ℝ) {m N : ℕ} (hm : m ≤ N) :
    terminalCDF r g (H*a) N - a^2 * (max 1 (∑ j, r j * (g j)⁻¹ ^ 2))^N ≤
      miss r g H m :=
  (sub_le_iff_le_add.mpr (terminal_le_miss_add hr one hg ha H N)).trans
    (miss_antitone hr one hg H hm)

end
end Birrell.Stat
