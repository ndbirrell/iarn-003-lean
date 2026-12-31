module

public import Birrell.ExLower
public import Birrell.ExCompact
public import Birrell.ExCompress
public import Birrell.ExModel

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

def defect (e : ℝ) (z : Data) :=
  slack e (projectorCost J (z.1*z.1ᴴ)) (pureScore z.1 z.2.1)
def loss (z : Data) := matchLoss (letters4 z.1) z.2.2

theorem defect_zero {e : ℝ} (lo : 0 ≤ e) (hi : e < 1/2)
    {z : Data} (hz : z ∈ feasible) :
    0 ≤ defect e z ∧ (defect e z = 0 → L3 e ≤ loss z) := by
  rcases z with ⟨A,O,D⟩
  change WeightedFour A ∧ (∀ j, BinaryObservable (O j)) ∧ NullExclusion D at hz
  rcases hz with ⟨ha,hO,hD⟩
  change 0 ≤ slack e (projectorCost J (A*Aᴴ)) (pureScore A O) ∧
    (slack e (projectorCost J (A*Aᴴ)) (pureScore A O) = 0 → L3 e ≤ matchLoss (letters4 A) D)
  rw [pureScore,as_margin lo hi.le]
  obtain ⟨q,a,b,V,ho,he⟩ := gram_spectrum ha
  obtain ⟨T,ht,f,g⟩ := transport ho.nn he
  have hc := (plane_bound ho ht J_proj J_rank.le f).1
  have hx : WeightedFour (frame V (spec q a b)) := by
    rw [diag_weighted,frame_gram V ho.nn,← he]
    exact diag_weighted.mp ha
  have hh := tangent lo hi.le hx ho (frame_gram V ho.nn) hc (fun _ => C e)
    (response (pureLetters A) O) (fun j => by rw [← f];exact cmp_bound (hO j) ht _ j)
  refine ⟨hh.1,fun eq => ?_⟩
  obtain ⟨rfl,_,rfl,rfl,r⟩ := hh.2 hi eq
  refine lower_three lo hi he (diag_weighted.mp ha) ?_ hD
  intro i l il
  simpa only [overlap,frame_gram V ho.nn,he] using r rfl i l il

theorem compact_slope {e r : ℝ} (lo : 0 ≤ e) (hi : e < 1/2) (hr : 0 < r) (lt : r < L3 e) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ feasible, r ≤ K*defect e z + loss z := by
  obtain ⟨h₁,h₂,h₃⟩ := feasible_cont
  have hl : Continuous loss := h₁
  have hd : Continuous (defect e) := by
    unfold defect slack pureScore
    have hs : Continuous (fun z : Data => ∑ j, response (pureLetters z.1) z.2.1 j) :=
      continuous_finsetSum _ (fun i _ => h₃ i)
    fun_prop
  let B := feasible ∩ {z | loss z ≤ r}
  have hc : IsCompact B := feasible_compact.inter_right (isClosed_le hl continuous_const)
  by_cases n : B.Nonempty
  · obtain ⟨w,hw,hmin⟩ := hc.exists_isMinOn n hd.continuousOn
    obtain ⟨dw,ew⟩ := defect_zero lo hi hw.1
    have h : 0 < defect e w := lt_of_le_of_ne dw fun h =>
      (not_le.mpr lt) ((ew h.symm).trans hw.2)
    refine ⟨r/defect e w,by positivity,fun z hz => ?_⟩
    have g := defect_zero lo hi hz
    by_cases b : loss z ≤ r
    · have m : defect e w ≤ defect e z := hmin ⟨hz,b⟩
      have l : 0 ≤ loss z := loss_nonneg
        (fun i => (letters4_pure (diag_weighted.mp hz.1) i).1) hz.2.2
      have t := mul_le_mul_of_nonneg_left m (show 0 ≤ r/defect e w by positivity)
      rw [div_mul_cancel₀ _ h.ne'] at t
      linarith
    · exact (le_of_not_ge b).trans (le_add_of_nonneg_left
        (mul_nonneg (by positivity) g.1))
  · refine ⟨1,one_pos,fun z hz => ?_⟩
    have l : r ≤ loss z := le_of_not_ge (fun h => n ⟨z,hz,h⟩)
    linarith [(defect_zero lo hi hz).1]

end
end Birrell.Decode
