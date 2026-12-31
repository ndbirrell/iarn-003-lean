module

public import Birrell
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option autoImplicit false

namespace Birrell.Stat
noncomputable section

def logT (x : ℝ) := (x-1)/(x+1)

def logPoly (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => logPoly t k + 2*t^(2*k+1)/(2*(k:ℝ)+1)

def logErr (t : ℝ) (k : ℕ) := 2*|t|^(2*k+1)/((2*(k:ℝ)+1)*(1-t^2))

private def term (t : ℝ) (k : ℕ) : ℝ := 2*(1/(2*(k:ℝ)+1))*t^(2*k+1)

theorem log_poly_sum (t : ℝ) (k : ℕ) :
    logPoly t k = ∑ j ∈ Finset.range k, 2 * t^(2*j+1) / (2*(j:ℝ)+1) := by
  induction k with
  | zero => simp [logPoly]
  | succ k ih => rw [logPoly, Finset.sum_range_succ, ih]

theorem abs_logT_lt_one {x : ℝ} (hx : 0 < x) : |logT x| < 1 := by
  unfold logT
  rw [abs_div,abs_of_pos (show 0 < x+1 by positivity), div_lt_one (by positivity), abs_lt]
  constructor <;> linarith

private theorem sum_series {x : ℝ} (hx : 0 < x) :
    HasSum (term (logT x)) (Real.log x) := by
  have e := abs_lt.mp (abs_logT_lt_one hx)
  have p : 0 < 1 + logT x := by linarith
  have q : 0 < 1 - logT x := by linarith
  have f : (1 + logT x)/(1 - logT x) = x := by
    rw [div_eq_iff q.ne']
    unfold logT
    field_simp
    ring
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (abs_logT_lt_one hx)
  rw [← Real.log_div p.ne' q.ne', f] at h
  exact h

private theorem term_major (t : ℝ) (k j : ℕ) :
    |term t (j+k)| ≤ 2*|t|^(2*k+1)/(2*(k:ℝ)+1) * (t^2)^j := by
  have h : (0 : ℝ) < 2*((j+k:ℕ):ℝ)+1 := by positivity
  unfold term
  rw [abs_mul, abs_mul, abs_div,abs_of_pos h, abs_one,
    abs_of_pos (by norm_num : (0:ℝ) < 2), ← pow_abs]
  calc
    _ = 2*|t|^(2*k+1)/(2*((j+k:ℕ):ℝ)+1) * (t^2)^j := by
      rw [show 2*(j+k)+1 = (2*k+1)+2*j by ring, pow_add, pow_mul, sq_abs]
      ring
    _ ≤ _ := by
      have d : 2*(k:ℝ)+1 ≤ 2*((j+k:ℕ):ℝ)+1 := by
        simp only [Nat.cast_add]
        linarith [(show 0 ≤ (j:ℝ) by positivity)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity) d) (by positivity)

/-- Appendix G. A finite odd series, with the denominator of the
first omitted term used for the entire geometric tail. -/
theorem log_bound {x : ℝ} (hx : 0 < x) (k : ℕ) :
    |Real.log x - logPoly (logT x) k| ≤ logErr (logT x) k := by
  let t := logT x
  have se : ∑ j ∈ Finset.range k, term t j = logPoly t k := by
    rw [log_poly_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold term
    ring
  have hs : HasSum (fun j => term t (j+k)) (Real.log x - logPoly t k) := by
    rw [← se]
    exact (hasSum_nat_add_iff' k).mpr (sum_series hx)
  have ht : t^2 < 1 := by
    have h : |t| < 1 := abs_logT_lt_one hx
    nlinarith [sq_abs t,abs_nonneg t]
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg t) ht).mul_left
    (2*|t|^(2*k+1)/(2*(k:ℝ)+1))
  have eq : logErr t k = (2*|t|^(2*k+1)/(2*(k:ℝ)+1)) * (1-t^2)⁻¹ := by
    rw [logErr, div_mul_eq_div_div, div_eq_mul_inv _ (1-t^2)]
  change |Real.log x - logPoly t k| ≤ logErr t k
  rw [eq, abs_le]
  exact ⟨hasSum_le (fun j => (abs_le.mp (term_major t k j)).1) hg.neg hs,
    hasSum_le (fun j => (abs_le.mp (term_major t k j)).2) hs hg⟩

theorem log_sandwich {x l u : ℝ} (hx : 0 < x) (k : ℕ)
    (hl : l ≤ logPoly (logT x) k - logErr (logT x) k)
    (hu : logPoly (logT x) k + logErr (logT x) k ≤ u) :
    l ≤ Real.log x ∧ Real.log x ≤ u := by
  obtain ⟨a,b⟩ := abs_le.mp (log_bound hx k)
  constructor <;> linarith

end
end Birrell.Stat
