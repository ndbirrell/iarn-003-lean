module

public import Birrell.SixResults

@[expose] public section
set_option autoImplicit false
namespace Birrell.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D k : ℕ} {γ M V θ y : ℝ}

/-- The score of the proposed two-rank strategy. -/
def twoValue (d : ℕ) (γ θ y : ℝ) := θ+(1-θ)*Phi (game d γ) 2 y

/-- Restrict the rank lottery from Theorem 1 by deleting just rank
three. Ranks above four are allowed in the comparison. -/
def noThreeScores (d D : ℕ) (γ M V : ℝ) : Set ℝ :=
  {s | ∃ w x, Admissible (uniform D) M V w x ∧ (∀ t, t.val = 1 → w t = 0) ∧
    s = ∑ t : Fin (D+1), w t * Phi (game d γ) (d-D+t.val) (x t)}

theorem phi_le_one (hg : 0 ≤ γ) (lo : 0 < k) (hi : k ≤ d) (hy : 0 ≤ y) :
    Phi (game d γ) k y ≤ 1 := by
  obtain ⟨_,hz,_⟩ := (rank_maximum (game d γ) lo hi hy).1
  exact rank_le_one hg hz

theorem phi_mono (G : Game d) (lo : 0 < k) (hi : k ≤ d)
    {x : ℝ} (hx : 0 ≤ x) (le : x ≤ y) : Phi G k x ≤ Phi G k y := by
  obtain ⟨q,hq,h⟩ := (rank_maximum G lo hi hx).1
  exact (rank_maximum G lo hi (hx.trans le)).2 ⟨q,hq,h.trans le⟩

/-- Rank two receives the adjusted budget y and rank four plays
perfectly with no alarms. Both constraints are met using the same
weights, including the case where one rank has zero weight. -/
theorem two_rank_lottery (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 ≤ γ)
    (ht : θ ∈ Set.Icc (0:ℝ) 1) (htv : θ = D*V/2)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hm : M = (1-θ)*y) :
    ∃ w x, Admissible (uniform D) M V w x ∧ w 0 = 1-θ ∧
      (∀ t : Fin (D+1), t.val = 2 → w t = θ) ∧
      (∀ t : Fin (D+1), t.val ≠ 0 → t.val ≠ 2 → w t = 0) ∧
      twoValue d γ θ y = ∑ t : Fin (D+1), w t * Phi (game d γ) (d-D+t.val) (x t) := by
  let k : Fin (D+1) := ⟨2,by omega⟩
  let w := fun i : Fin (D+1) =>
    (if i=0 then 1-θ else 0) + (if i=k then θ else 0)
  let x := fun i : Fin (D+1) => if i=0 then y else 0
  have ne : k ≠ 0 := by simp [k,Fin.ext_iff]
  have step (f : Fin (D+1) → ℝ) :
      (∑ i, w i*f i) = (1-θ)*f 0 + θ*f k := by
    simp [w,add_mul,ite_mul,Finset.sum_add_distrib]
  have hw : w ∈ weights (D+1) := by
    refine ⟨fun i => ?_,by simp [w,Finset.sum_add_distrib]⟩
    exact add_nonneg (ite_nonneg (sub_nonneg.mpr ht.2) le_rfl) (ite_nonneg ht.1 le_rfl)
  have x0 : x 0 = y := by simp [x]
  have xk : x k = 0 := by simp [x,ne]
  refine ⟨w,x,⟨hw,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro i
    unfold x
    split
    · exact hy
    · exact ⟨le_rfl,zero_le_one⟩
  · rw [step,x0,xk,mul_zero,add_zero,hm]
  · have dn : (D:ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    rw [step,missed_zero,mul_zero,zero_add,uniform_missed,htv]
    change (D:ℝ)*V/2*((2:ℕ)/(D:ℝ)) ≤ V
    apply le_of_eq
    push_cast
    field_simp
  · simp [w,ne.symm]
  · intro t e
    have z : t = k := Fin.ext e
    simp [w,z,ne]
  · intro t a b
    have u : t ≠ 0 := fun e => a (congrArg Fin.val e)
    have v : t ≠ k := fun e => b (congrArg Fin.val e)
    simp [w,u,v]
  · rw [step,x0,xk,show d-D=2 by omega]
    change twoValue _ _ _ _ = (1-θ)*Phi (game d γ) 2 y + θ*Phi (game d γ) 4 0
    rw [four_at_zero hd hg,twoValue,mul_one,add_comm]

theorem two_rank_mem (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 ≤ γ)
    (ht : θ ∈ Set.Icc (0:ℝ) 1) (htv : θ = D*V/2)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hm : M = (1-θ)*y) :
    twoValue d γ θ y ∈ noThreeScores d D γ M V := by
  obtain ⟨w,x,ha,_,_,hz,he⟩ := two_rank_lottery dim hd hg ht htv hy hm
  exact ⟨w,x,ha,fun t e => hz t (by omega) (by omega),he⟩

theorem noThree_subset :
    noThreeScores d D γ M V ⊆ envelope (game d γ) (uniform D) M V := by
  rintro _ ⟨w,x,ha,_,e⟩
  exact ⟨w,x,ha,e⟩

end
end Birrell.Eight
