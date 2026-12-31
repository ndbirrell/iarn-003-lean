module

public import Birrell.DecodeLemma

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

def response (Z : Fin 4 → Mat) (O : Fin 3 → Mat) (j : Fin 3) :=
  (O j * walsh Z j).trace.re

def margin (e : ℝ) (u v : Fin 3 → ℝ) (c : ℝ) :=
  S e + (∑ j, (u j)^2) - 2*(∑ j, u j*v j) + 8*(1-2*e)*(c-e)

theorem C_sq {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) : (C e)^2 = S e/3 :=
  Real.sq_sqrt (by unfold S; nlinarith)

theorem pair_index (i l : Fin 4) (h : i ≠ l) : ∃ j, signD j i = signD j l := by
  fin_cases i <;> fin_cases l <;> first | contradiction | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩

theorem tangent {e q a b c : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    {X : M 4 4} {V : unitary (M 4 4)} (hx : WeightedFour X)
    (ho : Ordered q a b) (he : Xᴴ*X = spectralMat V (spec q a b))
    (hc : q ≤ c) (u v : Fin 3 → ℝ) (hv : ∀ j, |v j| ≤ bias X j) :
    0 ≤ margin e u v c ∧ (e < 1/2 → margin e u v c = 0 →
    q=e ∧ c=q ∧ a=0 ∧ b=0 ∧ (u = (fun _ => C e) →
      ∀ i l, i ≠ l → overlap X i l = (1-2*e)^2/3)) := by
  obtain ⟨h,z,r⟩ := gram_bound hx ho he
  let t := fun j => (bias X j)^2 - (v j)^2 + (u j-v j)^2
  have d (j) : (v j)^2 ≤ (bias X j)^2 := sq_le_sq.mpr ((hv j).trans (le_abs_self _))
  have tn (j) (_ : j ∈ Finset.univ) : 0 ≤ t j :=
    add_nonneg (sub_nonneg.mpr (d j)) (sq_nonneg _)
  have ht := Finset.sum_nonneg tn
  have gc : 0 ≤ gap X q := le_trans (by positivity) h
  have p := mul_nonneg (show 0 ≤ 8*(1-2*e) by linarith) (sub_nonneg.mpr hc)
  have id : margin e u v c = gap X q + (∑ j, t j) + 8*(q-e)^2 + 8*(1-2*e)*(c-q) := by
    simp only [margin,gap,t,S,Fin.sum_univ_three]
    ring
  constructor
  · rw [id]; linarith [sq_nonneg (q-e)]
  intro lt eq
  rw [id] at eq
  have q0 : q=e := by nlinarith [sq_nonneg (q-e)]
  have c0 : c=q := by
    by_contra hne
    linarith [mul_pos (show 0 < 8*(1-2*e) by linarith)
      (sub_pos.mpr (lt_of_le_of_ne hc (Ne.symm hne))),sq_nonneg (q-e)]
  obtain ⟨ha,hb⟩ := z.mp (by linarith [sq_nonneg (q-e)])
  refine ⟨q0,c0,ha,hb,?_⟩
  intro hu i l il
  obtain ⟨j,hj⟩ := pair_index i l il
  have tj := (Finset.sum_eq_zero_iff_of_nonneg tn).mp
    (show (∑ j, t j) = 0 by linarith [sq_nonneg (q-e)]) j (Finset.mem_univ _)
  unfold t at tj
  have vv : u j = v j := by nlinarith [d j,sq_nonneg (u j-v j)]
  have bb : (bias X j)^2 = (C e)^2 := by
    rw [← vv,hu] at tj
    simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at tj
    linarith
  have rr := r j i l il hj
  rw [ha,hb,q0,bb,C_sq lo hi] at rr
  have h0 := abs_nonpos_iff.mp (show |overlap X i l + 4*(1-e)*e - S e/3| ≤ 0 by simpa using rr)
  unfold S at h0
  linarith

end
end Birrell.Decode
