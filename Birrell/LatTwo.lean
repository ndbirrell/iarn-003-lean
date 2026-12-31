module

public import Birrell.LatPlane
public import Birrell.SixPerfect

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

/-- Compress a zero-cost strategy and its readouts to a physical qubit.
No purity or prescribed choice of omitted label is required. -/
theorem qubit (h : ∀ i, Density (ρ i)) (p : IsStarProjection P) (r : P.rank=2)
    (e : ∀ j, BinaryEffects (E j) (F j)) (l : NullExclusion D) (zero : paperCost P ρ = 0) :
    ∃ (ρ' : Fin 4 → M 2 2) (E' F' : Fin 3 → M 2 2) (L : Fin 4 → M 2 2),
      (∀ i, Density (ρ' i)) ∧ (∀ j, BinaryEffects (E' j) (F' j)) ∧ NullExclusion L ∧
      paperSuccess ρ' E' F' = paperSuccess ρ E F ∧ matchLoss ρ' L = matchLoss ρ D := by
  obtain ⟨T,a,b⟩ := frame p r
  have k := cost_sum4 P ρ h
  rw [zero,mul_zero] at k
  have f (i) : P*ρ i=ρ i := by
    have z := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
      (fun j _ => pairing_nonneg (star_pos p.one_sub) (h j).1)).mp k i (Finset.mem_univ _)
    have m := pairing_zero (star_pos p.one_sub) (h i).1 z
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at m;exact m.symm
  have g (i) := right_fixed (h i).1.isHermitian p.isSelfAdjoint (f i)
  let c := fun X : Mat => Tᴴ*X*T
  have tr (i) : (c (ρ i)).trace = 1 := by unfold c;rw [trace_mul_cycle,b,f,(h i).2]
  have pos (X : Mat) (u : X.PosSemidef) : (c X).PosSemidef := u.conjTranspose_mul_mul_same T
  have id (X : Mat) (i) : (c X * c (ρ i)).trace = (X*ρ i).trace := by
    unfold c
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (Tᴴ*X) T,b,Matrix.mul_assoc _ P,f,
      Matrix.mul_assoc Tᴴ,trace_mul_cycle,b,trace_mul_comm P,Matrix.mul_assoc,g]
  obtain ⟨s,hs⟩ := l.2.2
  refine ⟨c ∘ ρ,c ∘ E,c ∘ F,c ∘ D,fun i => ⟨pos _ (h i).1,tr i⟩,
    fun j => ⟨pos _ (e j).1,pos _ (e j).2.1,?_⟩,
    ⟨fun i => pos _ (l.1 i),?_,⟨s,by simp [c,hs]⟩⟩,?_,?_⟩
  · change Tᴴ*E j*T + Tᴴ*F j*T = 1
    rw [← Matrix.add_mul,← Matrix.mul_add,(e j).2.2,Matrix.mul_one,a]
  · change ∑ i, Tᴴ*D i*T = 1
    rw [← Matrix.sum_mul,← Matrix.mul_sum,l.2.1,Matrix.mul_one,a]
  · have o (j i) : correctEffect (c ∘ E) (c ∘ F) j i = c (correctEffect E F j i) := by
      fin_cases j <;> fin_cases i <;> rfl
    simp only [paperSuccess,o,Function.comp_apply,id]
  · simp only [matchLoss,Function.comp_apply,id]

theorem realize_planar (hd : 2 ≤ d) {z : ℝ} (hz : 0 ≤ z) (ht : z ≤ 1/3) :
    ∃ (ρ : Fin 4 → M d d) (P : M d d) (E F : Fin 3 → M d d) (L : Fin 4 → M d d),
      (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
      (∀ j, BinaryEffects (E j) (F j)) ∧ NullExclusion L ∧ paperCost P ρ = 0 ∧
      paperSuccess ρ E F = win z ∧ matchLoss ρ L = 1-rad z := by
  rcases hd.eq_or_lt with rfl|h
  · obtain ⟨A,B,C,G,L,h,p,r,e,l,c,x,y⟩ := planar_witness (d:=3) le_rfl hz ht
    obtain ⟨ρ,E,F,D,g,b,n,w,m⟩ := qubit h p r e l c
    refine ⟨ρ,1,E,F,D,g,⟨by change (1 : M 2 2)*1=1; simp,by change (1:M 2 2)ᴴ=1; simp⟩,by simp,b,n,?_,w.trans x,m.trans y⟩
    norm_num [paperCost,trace_sum,fun i => (g i).2]
  · exact planar_witness h hz ht

end
end Birrell.Lat
