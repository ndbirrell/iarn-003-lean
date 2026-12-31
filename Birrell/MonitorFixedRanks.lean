module

public import Birrell.MonitorReduction

/-! Fixed-state minimisation between Theorem 1 and Corollary 2. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}

theorem density_spectrum_sorted {ρ : M d d} (h : Density ρ) :
    ∃ (V : unitary (M d d)) (s : Fin d → ℝ),
      ρ = spectralMat V s ∧ Antitone s ∧ ∀ i, s i ∈ Set.Icc (0:ℝ) 1 := by
  apply sorted_effect h.1
  let V := h.1.isHermitian.eigenvectorUnitary
  let s := h.1.isHermitian.eigenvalues
  have he : ρ = spectralMat V s := spectral_rep h.1.isHermitian
  have sum : ∑ i, s i = 1 := by
    have e := h.2
    rw [he,spectral_trace] at e
    simpa using congrArg Complex.re e
  have hi (i) : s i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => h.1.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq sum
  have eq : 1 - ρ = spectralMat V (fun i => 1-s i) := by
    have one : (1 : M d d) = spectralMat V (fun _ => 1) := by
      simp only [spectralMat, Complex.ofReal_one, diagonal_one,Matrix.mul_one]
      exact Eq.symm V.property.2
    rw [one,he,spectralMat,spectralMat,spectralMat,← Matrix.sub_mul,← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [eq]
  exact spec_pos V fun i => sub_nonneg.mpr (hi i)

private theorem difference_sum (k : ℕ) (s : Fin d → ℝ) :
    (∑ i, s i) - (∑ i : Fin d, if i.val < k then s i else 0) =
    ∑ i : Fin d, if k ≤ i.val then s i else 0 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val < k
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h]

theorem leading_cost {ρ : M d d} (hρ : Density ρ) {V : unitary (M d d)}
    {s : Fin d → ℝ} (he : ρ = spectralMat V s) (k : ℕ) :
    projectorCost (leading V k) ρ = ∑ i : Fin d, if k ≤ i.val then s i else 0 := by
  have htr : (∑ i, s i) = 1 := by
    have h := hρ.2
    rw [he,spectral_trace] at h
    simpa using congrArg Complex.re h
  rw [projectorCost,leading,he,spectral_mul,spectral_trace,Complex.ofReal_re,
    ← difference_sum,htr]
  simp [ite_mul]

/-- A rank k projector cannot discard less than the bottom d-k mass. -/
theorem tail_le_cost {ρ P : M d d} (hρ : Density ρ) {V : unitary (M d d)}
    {s : Fin d → ℝ} (he : ρ = spectralMat V s) (ho : Antitone s)
    (hb : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) (hp : IsStarProjection P)
    {k : ℕ} (hk : P.rank = k) :
    (∑ i : Fin d, if k ≤ i.val then s i else 0) ≤ projectorCost P ρ := by
  have hq := hp.one_sub
  have htr : ((1-P) * ρ).trace.re = projectorCost P ρ := by
    rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,hρ.2,Complex.sub_re,Complex.one_re]
    rfl
  by_cases lt : k < d
  · let a : Fin d := ⟨k,lt⟩
    have r : ((1-P).rank : ℝ) = ∑ i : Fin d, if a ≤ i then (1:ℝ) else 0 := by
      have pr := projection_rank_trace (leading_rank V lt.le).1
      rw [leading, spectral_trace, Complex.ofReal_re] at pr
      have f := (leading_rank V lt.le).2
      unfold leading at f
      rw [f] at pr
      rw [← projection_rank_trace hq,trace_sub,Complex.sub_re,projection_rank_trace hp,hk,
        trace_one,Complex.natCast_re,Fintype.card_fin]
      simpa [a,Fin.le_def,pr] using (difference_sum k (fun _ : Fin d => (1:ℝ)))
    have fan := residual_ky_fan (V := V) ho hb a hq r.le
    rw [← he,Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re,htr,
      projection_rank_trace hq,r] at fan
    have sp : (∑ i : Fin d, if a ≤ i then 1 - s i else 0) =
        (∑ i : Fin d, if a ≤ i then (1:ℝ) else 0) -
        (∑ i : Fin d, if k ≤ i.val then s i else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change (if k ≤ i.val then _ else _) = (if k ≤ i.val then _ else _) - _
      split <;> simp
    rw [sp] at fan
    linarith only [fan]
  · have e (i : Fin d) : ¬ k ≤ i.val := by omega
    simp only [e,↓reduceIte,Finset.sum_const_zero,← htr]
    have ps := posSemidef_conjTranspose_mul_self (1-P)
    rw [show (1-P)ᴴ = 1-P from hq.isSelfAdjoint,
      show (1-P)*(1-P) = 1-P from hq.isIdempotentElem] at ps
    exact pairing_nonneg ps hρ.1

theorem tail_slots (hd : D < d) (s : Fin d → ℝ) (t : Fin (D+1)) :
    (∑ i : Fin d, if d-D+t.val ≤ i.val then s i else 0) =
      ∑ j : Fin D, if t.val ≤ j.val then s (slot hd j) else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => slot hd j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    have a := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [slot,a]⟩
  · intro i _ j _ he
    exact Fin.ext (Nat.add_left_cancel (show d-D+i.val = d-D+j.val from congrArg Fin.val he))
  · intro i hi
    have a := (Finset.mem_filter.mp hi).2
    refine ⟨⟨i.val-(d-D),by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · simp only; omega
    · ext; simp [slot]; omega


variable {π : Fin D → ℝ} {b c : ℝ}

def rankCharge (_hd : D < d) (π : Fin D → ℝ) (s : Fin d → ℝ) (b c : ℝ)
    (t : Fin (D+1)) : ℝ :=
  b * (∑ i : Fin d, if d-D+t.val ≤ i.val then s i else 0) + c * missed π t

def slotPrice (hd : D < d) (π : Fin D → ℝ) (s : Fin d → ℝ) (b c : ℝ) :=
  ∑ j, min (b*s (slot hd j)) (c*π j)

private theorem prefix_cut {f g : Fin D → ℝ} (hf : Monotone f) (hg : Antitone g) :
    ∃ t : Fin (D+1), ∀ j : Fin D, j.val < t.val ↔ f j ≤ g j := by
  let J := Finset.univ.filter (fun j => f j ≤ g j)
  by_cases h : J.Nonempty
  · let i := J.max' h
    refine ⟨i.succ,fun j => ?_⟩
    have a : f i ≤ g i := (Finset.mem_filter.mp (J.max'_mem h)).2
    change j.val < i.val+1 ↔ _
    rw [Nat.lt_succ_iff]
    exact ⟨fun hj => (hf (show j ≤ i from hj)).trans (a.trans (hg hj)),
      fun hj => J.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩
  · refine ⟨0,fun j => ⟨fun hj => by simp at hj,fun hj => ?_⟩⟩
    exact (h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩).elim

theorem rank_charge_min (hd : D < d) (hp : Prior π) {s : Fin d → ℝ} (ho : Antitone s)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    IsLeast (Set.range (rankCharge hd π s b c)) (slotPrice hd π s b c) := by
  have hf : Monotone (fun j => c * π j) := fun _ _ h => mul_le_mul_of_nonneg_left (hp.2.1 h) hc
  have hg : Antitone (fun j => b * s (slot hd j)) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (ho (Nat.add_le_add_left h _)) hb
  obtain ⟨t,ht⟩ := prefix_cut hf hg
  constructor
  · refine ⟨t,?_⟩
    rw [rankCharge,tail_slots hd,missed,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j.val < t.val
    · simp [h,not_le.mpr h,min_eq_right ((ht j).mp h)]
    · have k := le_of_not_ge (mt (ht j).mpr h)
      simp [h,le_of_not_gt h,min_eq_left k]
  · rintro _ ⟨u,rfl⟩
    rw [rankCharge,tail_slots hd,missed,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h : j.val < u.val
    · simp [h,not_le.mpr h]
    · simp [h,le_of_not_gt h]

/-- Weighted costs possible when the game preparations are fixed. -/
def detectorCharges (ρ : M d d) (π : Fin D → ℝ) (b c : ℝ) : Set ℝ :=
  {x | ∃ S F σ, Detector S F σ ∧ x = b*projectorCost S ρ + c*auxError π F σ}

/-- Both minima in the fixed-state example between Theorem 1 and
Corollary 2, including ties and either or both prices zero. -/
theorem fixed_minima (hd : D < d) (hp : Prior π) {ρ : M d d} (hρ : Density ρ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ (V : unitary (M d d)) (s : Fin d → ℝ),
      ρ = spectralMat V s ∧ Antitone s ∧
      IsLeast (Set.range (rankCharge hd π s b c)) (slotPrice hd π s b c) ∧
      IsLeast (detectorCharges ρ π b c) (slotPrice hd π s b c) := by
  obtain ⟨V,s,he,ho,hs⟩ := density_spectrum_sorted hρ
  have hl := rank_charge_min hd hp ho hb hc
  refine ⟨V,s,he,ho,hl,?_,?_⟩
  · obtain ⟨t,ht⟩ := hl.1
    obtain ⟨hP,hr⟩ := leading_rank V (k := d-D+t.val) (by omega)
    obtain ⟨F,σ,hD,ha,_⟩ := pass_projector hd hp hP (t := t) hr
    refine ⟨_,F,σ,hD,?_⟩
    rw [ha,leading_cost hρ he]
    exact ht.symm
  · rintro _ ⟨S,F,σ,h,rfl⟩
    obtain ⟨w,P,hw,ht,hP,hm,hv⟩ := reduce_detector hd hp h hρ
    have step (t : Fin (D+1)) : w t * slotPrice hd π s b c ≤
        b * (w t * projectorCost (P t) ρ) + c * (w t * missed π t) := by
      have bound := tail_le_cost hρ he ho hs (hP t).1 (hP t).2
      have lo := (hl.2 (Set.mem_range_self t)).trans
        (add_le_add (mul_le_mul_of_nonneg_left bound hb) (le_refl (c * missed π t)))
      linarith only [mul_le_mul_of_nonneg_left lo (hw t)]
    have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
    rw [← Finset.sum_mul,ht,one_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at bound
    exact bound.trans (add_le_add (mul_le_mul_of_nonneg_left hm hb)
      (mul_le_mul_of_nonneg_left hv hc))

end
end Birrell.Monitor
