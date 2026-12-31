module

public import Birrell.ExCompress

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- The required singular-value identification also works at leakage zero.
We only need the second moment and the plane comparison. -/
theorem mean_to_gram {A : M 4 4} {e : ℝ} (_lo : 0 ≤ e) (hi : e ≤ 1/2)
    (ha : WeightedFour A)
    (hm : A*Aᴴ = Matrix.diagonal (fun i => (spec e 0 0 i : ℂ))) :
    ∃ V : unitary (M 4 4), Aᴴ*A = spectralMat V (spec e 0 0) := by
  obtain ⟨q,a,b,V,ho,he⟩ := gram_spectrum ha
  obtain ⟨T,ht,f,_⟩ := transport ho.nn he
  have le := (plane_bound ho ht J_proj J_rank.le f).1
  rw [hm,projectorCost,trace_mul_comm,trJ] at le
  simp [spec] at le
  have hh : A*Aᴴ = spectralMat 1 (spec e 0 0) := by simp [hm,spectralMat]
  have tr : (Aᴴ*A*(Aᴴ*A)).trace = (A*Aᴴ*(A*Aᴴ)).trace := by
    rw [Matrix.mul_assoc,trace_mul_comm Aᴴ]
    simp only [Matrix.mul_assoc]
  rw [he,hh,spectral_mul,spectral_mul,spectral_trace,spectral_trace,Complex.ofReal_inj] at tr
  simp [spec,Fin.sum_univ_succ] at tr
  have z : 0 ≤ (e-q)*(1-2*e) := mul_nonneg (by linarith) (by linarith)
  have qe : q=e := by nlinarith [sq_nonneg (e-q),sq_nonneg a,sq_nonneg b]
  subst q
  have az : a=0 := by nlinarith [sq_nonneg a,sq_nonneg b]
  have bz : b=0 := by nlinarith [sq_nonneg a,sq_nonneg b]
  subst a b
  exact ⟨V,he⟩

end
end Birrell.Decode
