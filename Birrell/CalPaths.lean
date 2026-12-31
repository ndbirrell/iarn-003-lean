module

public import Birrell.TenResults

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}

variable {ι : Type} [Fintype ι] {w f : ι → ℝ} {N : ℕ}

/-- Independent starts conditional on a fixed regime. -/
def pathMass (w : ι → ℝ) (x : Fin N → ι) := ∏ i, w (x i)
def inverseMoment (w f : ι → ℝ) := ∑ j, w j * (Real.sqrt (f j))⁻¹

def NoCross (f : ι → ℝ) (H : ℝ) (x : Fin N → ι) : Prop :=
  ∀ k : ℕ, k ≤ N → (∏ i, if (i : Fin N).val < k then f (x i) else 1) < H

open scoped Classical in
def miss (w f : ι → ℝ) (H : ℝ) (N : ℕ) :=
  ∑ x : Fin N → ι, if NoCross f H x then pathMass w x else 0

theorem path_sum (w : ι → ℝ) (N : ℕ) :
    ∑ x : Fin N → ι, pathMass w x = (∑ j, w j)^N := by
  unfold pathMass
  rw [← Fintype.prod_sum (κ:=fun _ => ι) (fun _ : Fin N => w)]
  simp

theorem miss_prob (h : ∀ j, 0 ≤ w j) (one : ∑ j, w j = 1) (f : ι → ℝ) (H : ℝ) (N : ℕ) :
    0 ≤ miss w f H N ∧ miss w f H N ≤ 1 := by
  classical
  have nn (x : Fin N → ι) : 0 ≤ pathMass w x := Finset.prod_nonneg fun i _ => h (x i)
  constructor
  · exact Finset.sum_nonneg (fun x _ => by split; exact nn x; exact le_rfl)
  · have e := path_sum w N
    rw [one,one_pow] at e
    exact le_trans (Finset.sum_le_sum (fun x _ => by split; exact le_rfl; exact nn x)) e.le

/-- Direct finite-product Markov bound. No stopping-time identity is
assumed. Absence of an earlier crossing forces the final product below H. -/
theorem miss_bound (h : ∀ j, 0 ≤ w j) (hf : ∀ j, 0 < f j)
    {H : ℝ} (hh : 0 < H) (N : ℕ) :
    miss w f H N ≤ Real.sqrt H * (inverseMoment w f)^N := by
  classical
  let u := fun j => w j * (Real.sqrt (f j))⁻¹
  have eq (x : Fin N → ι) :
      pathMass u x = pathMass w x * (Real.sqrt (∏ i, f (x i)))⁻¹ := by
    rw [Real.sqrt_prod Finset.univ (fun i _ => (hf (x i)).le)]
    simp [pathMass,u,Finset.prod_mul_distrib]
  rw [miss,show inverseMoment w f = ∑ j, u j by rfl,← path_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have nn : 0 ≤ pathMass w x := Finset.prod_nonneg fun i _ => h (x i)
  have pos : 0 < ∏ i, f (x i) := Finset.prod_pos fun i _ => hf (x i)
  rw [eq,mul_left_comm]
  split
  · rename_i hx
    have t : ∏ i, f (x i) < H := by simpa only [Fin.isLt,ite_true] using hx N le_rfl
    have k := Real.sqrt_le_sqrt t.le
    have z := (one_le_div (Real.sqrt_pos.mpr pos)).mpr k
    rw [div_eq_mul_inv] at z
    exact le_mul_of_one_le_right nn z
  · positivity

end
end Birrell.Cal
