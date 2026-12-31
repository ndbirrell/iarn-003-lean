module

public import Birrell.LatBloch
public import Birrell.LatBlock
public import Birrell.LatPerturb
public import Birrell.LatSwap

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

theorem upper_U (h : Projected ρ P σ t q) (he : ∀ j, BinaryEffects (E j) (F j)) :
    paperSuccess ρ E F ≤ 1/2 + q/2 + (∑ j, Real.sqrt (measureU P ρ j))/6 := by
  have tr (i) : (withPrior ρ i).trace = 1/4 := by
    rw [withPrior,trace_smul,(h.dens i).2,smul_eq_mul,mul_one]
  rw [paper_success_eq,binarySuccess,born_formula tr (fun j => (he j).2.2)]
  have e (j) : walsh (withPrior ρ) j = part ρ j := by
    fin_cases j <;> simp [part,walsh,withPrior,smul_add,smul_sub]
  simp_rw [e]
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => read_bound h (he j).observable j)
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at a
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  linarith

theorem binary_global (hr : ∀ i, Ray (ρ i)) (hp : IsStarProjection P) (rank : P.rank=2)
    (he : ∀ j, BinaryEffects (E j) (F j)) :
    paperSuccess ρ E F ≤ 1/2+Real.sqrt 3/6+(1/2+Real.sqrt 3/2)*paperCost P ρ := by
  have d := fun i => (hr i).1
  rcases lt_or_ge (paperCost P ρ) (1/4) with u|u
  · obtain ⟨σ,t,h⟩ := project hr hp rank u
    obtain ⟨r,n,s⟩ := radius h
    have hn (i) : 0 ≤ measureU P ρ i := add_nonneg (mul_nonneg (by norm_num) (frob_nn _)) (mul_nonneg (by norm_num) (frob_nn _))
    exact (upper_U h he).trans (global_binary (cost_nn d hp) hn (total h n s).2.2)
  · have a : 3/2 ≤ Real.sqrt 3 := by
      nlinarith [Real.sqrt_nonneg (3:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    nlinarith only [success_le_one d he,a,u,
      mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr u)]

theorem U_nn (P : Mat) (ρ : Fin 4 → Mat) (i) : 0 ≤ measureU P ρ i := by
  exact add_nonneg (mul_nonneg (by norm_num) (frob_nn _)) (mul_nonneg (by norm_num) (frob_nn _))

theorem binary_local (h : Projected ρ P σ t q) {z : ℝ} {T : M d 2} (ax : Axis P σ z T)
    (sm : q ≤ 1/200) (he : ∀ j, BinaryEffects (E j) (F j)) :
    paperSuccess ρ E F ≤ win (min z (1/3)) + 1.52*q := by
  obtain ⟨r,n,s⟩ := radius h
  obtain ⟨k,tot,_⟩ := total h n s
  have a := h.cost
  have p : 0 ≤ q := by linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => h.tn i)]
  have j (i) : 0 ≤ 2*sqF (part σ i) := mul_nonneg (by norm_num) (frob_nn _)
  have norm := (geometry h ax).1
  have use (x a b : Fin 3 → ℝ) := local_binary (x:=x) (a:=a) (b:=b) p sm (le_min ax.lo (by norm_num : (0:ℝ)≤1/3)) (min_le_right _ _) n
    j (U_nn P ρ) k norm tot
  apply (upper_U h he).trans
  by_cases lo : r < 1/4
  · choose A B e using perturb h n lo s
    exact use (x:=fun j => sqF (P*part ρ j*(1-P))) (a:=A) (b:=B) (fun _ => e)
  · exact use (x:=0) (a:=0) (b:=0) (fun t => False.elim (lo t))

end
end Birrell.Lat
