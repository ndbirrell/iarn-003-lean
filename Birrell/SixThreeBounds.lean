module

public import Birrell.SixCommon
public import Birrell.SixQutrit

@[expose] public section
set_option autoImplicit false
namespace Birrell.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {γ x M V : ℝ} {π : Fin 1 → ℝ}

theorem only_prior (hp : Prior π) : π = uniform 1 := by
  funext i
  fin_cases i
  simpa [uniform] using hp.2.2

theorem full_qutrit (hg : 0 ≤ γ) {z : ℝ × ℝ}
    (h : z ∈ rankPairs (game 3 γ) 3) : z.2 ≤ 7/8 := by
  have t := (price_le_iff (game 3 γ) (k := 3) (by decide) le_rfl
    (b := 0) le_rfl).mp (price_qutrit hg le_rfl).le z h
  simpa using t

theorem plane_qutrit (hg : 0 ≤ γ) {z : ℝ × ℝ} (h : z ∈ rankPairs (game 3 γ) 2) :
    z.2 ≤ 7/8 ∧ (z.2 = 7/8 → 1/4 ≤ z.1) :=
  face (fun _ hy => qutrit_plane_bound hg hy) h

theorem plane_ceiling (hg : 0 ≤ γ) (hx : 0 ≤ x) :
    Phi (game 3 γ) 2 x ≤ 7/8 ∧ (Phi (game 3 γ) 2 x = 7/8 ↔ 1/4 ≤ x) := by
  have mx := rank_maximum (game 3 γ) (k := 2) (by decide) (by decide) hx
  obtain ⟨q,hq,le⟩ := mx.1
  have b := plane_qutrit hg hq
  refine ⟨b.1,fun h => (b.2 h).trans le,fun h => le_antisymm b.1 ?_⟩
  exact mx.2 ⟨1/4,subset_convexHull ℝ _ (qutrit_plane_point γ),h⟩

theorem three_upper (hp : Prior π) (hg : 0 ≤ γ) (hm : 0 ≤ M) (hv : 0 ≤ V) :
    optimum (game 3 γ) π M V ≤ 7/8 := by
  apply optimum_bound _ (by decide) hp hm hv
  intro t z hz
  fin_cases t
  · exact (plane_qutrit hg hz).1
  · exact full_qutrit hg hz

/-- A three-dimensional optimum uses at most V of the full rank. If
V is below one, the plane portion is nonempty and its cost can be
compared with the budget per remaining trial. -/
theorem three_parts (hp : Prior π) (hg : 0 ≤ γ) (hm : 0 ≤ M) (hv : 0 ≤ V) :
    ∃ (u : ℝ) (z : ℝ × ℝ), 0 ≤ u ∧ u ≤ V ∧
      z ∈ rankPairs (game 3 γ) 2 ∧ (1-u)*z.1 ≤ M ∧
      optimum (game 3 γ) π M V ≤ blend z.2 (7/8) u := by
  rw [only_prior hp]
  obtain ⟨w,y,hw,hy,hc,he,hs⟩ :=
    optimal_lottery (game 3 γ) (by decide : 1 < 3) (uniform_prior (by decide)) hm hv
  have u := hw.2
  rw [Fin.sum_univ_two] at u hc he hs
  have z : w 0 = 1-w 1 := by linarith only [u]
  have p : y 0 ∈ rankPairs (game 3 γ) 2 := hy 0
  have q : y 1 ∈ rankPairs (game 3 γ) 3 := hy 1
  refine ⟨w 1,y 0,hw.1 1,?_,p,?_,?_⟩
  · simpa [uniform_missed] using he
  · rw [← z]
    exact (le_add_of_nonneg_right (mul_nonneg (hw.1 1) (rank_cost q).1)).trans hc
  · rw [← hs,blend,← z]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (full_qutrit hg q) (hw.1 1))

end
end Birrell.Six
