module

public import Birrell.LatData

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

def Ray (A : Mat) : Prop := Density A ∧ ∀ H : Mat, A*H*A=(H*A).trace • A

theorem Ray.sq {A : Mat} (h : Ray A) : A*A=A := by
  simpa [h.1.2] using h.2 1

theorem ray_outer (v : M d 1) (tr : (v*vᴴ).trace=1) : Ray (v*vᴴ) := by
  refine ⟨⟨posSemidef_self_mul_conjTranspose v,tr⟩,fun H => ?_⟩
  have e : vᴴ * H * v = (H*(v*vᴴ)).trace • (1:M 1 1) := by
    rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc]
    ext i j
    fin_cases i;fin_cases j
    simp [trace]
  rw [Matrix.mul_assoc v,← Matrix.mul_assoc,Matrix.mul_assoc v (vᴴ*H),
      e,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]

theorem cost_sum4 (P : Mat) (ρ : Fin 4 → Mat) (hd : ∀ i, Density (ρ i)) :
    ∑ i, ((1-P)*ρ i).trace.re = 4 * paperCost P ρ := by
  simp [Matrix.sub_mul,trace_sub,fun i => (hd i).2,paperCost,Matrix.mul_sum,trace_sum,Complex.re_sum,
    Finset.sum_sub_distrib]
  ring

theorem cost_nn (h : ∀ i, Density (ρ i)) (p : IsStarProjection P) : 0 ≤ paperCost P ρ := by
  have n := Finset.sum_nonneg (s:=Finset.univ)
    (fun i _ => pairing_nonneg (star_pos p.one_sub) (h i).1)
  exact nonneg_of_mul_nonneg_right ((cost_sum4 P ρ h) ▸ n : 0 ≤ 4 * paperCost P ρ) (by norm_num : (0:ℝ) < 4)

theorem project (h : ∀ i, Ray (ρ i)) (hp : IsStarProjection P) (hr : P.rank = 2)
    (c : paperCost P ρ < 1/4) : ∃ σ t, Projected ρ P σ t (paperCost P ρ) := by
  let t := fun i => ((1-P)*ρ i).trace.re
  have n (i) : 0 ≤ t i := pairing_nonneg (star_pos hp.one_sub) (h i).1.1
  have s : ∑ i, t i = 4*paperCost P ρ := cost_sum4 P ρ fun i => (h i).1
  have u (i) : 0 < 1-t i := by
    have l := Finset.single_le_sum (s:=Finset.univ) (fun i _ => n i) (Finset.mem_univ i)
    linarith
  let A := fun i => P*ρ i*P
  have pp : P*P=P := hp.isIdempotentElem
  have ps (i) : (A i).PosSemidef := by
    have b := (h i).1.1.mul_mul_conjTranspose_same P
    rwa [show Pᴴ=P from hp.isSelfAdjoint] at b
  have tr (i) : (A i).trace = ((1-t i:ℝ):ℂ) := by
    have pos := Complex.nonneg_iff.mp (ps i).trace_nonneg
    apply Complex.ext
    · rw [show A i=P*ρ i*P by rfl,trace_mul_cycle,pp]
      simp [t,Matrix.sub_mul,trace_sub,(h i).1.2]
    · simpa using pos.2.symm
  let σ := fun i => (((1-t i)⁻¹:ℝ):ℂ) • A i
  refine ⟨σ,t,hp,hr,fun i => (h i).1,fun i => (h i).sq,n,fun i => by linarith [u i],
    s,fun _ => rfl,?_,?_,?_,?_⟩
  · intro i
    refine ⟨(ps i).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (u i).le)),?_⟩
    unfold σ
    rw [trace_smul,smul_eq_mul,tr,Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast (u i).ne')]
  · intro i
    have e : A i * A i = ((1-t i:ℝ):ℂ) • A i := by
      have a := (h i).2 P
      have b := tr i
      rw [show A i=P*ρ i*P by rfl,trace_mul_cycle,pp] at b
      rw [b] at a
      unfold A
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (P*ρ i) P,pp,
        Matrix.mul_assoc P,Matrix.mul_assoc P,a,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
    unfold σ
    rw [Matrix.smul_mul,Matrix.mul_smul,e,smul_smul _ ((1-t i:ℝ):ℂ),Complex.ofReal_inv,
      inv_mul_cancel₀ (by exact_mod_cast (u i).ne'),one_smul]
  · intro i
    unfold σ A
    rw [Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,pp]
  · intro i
    unfold σ
    rw [smul_smul,Complex.ofReal_inv,mul_inv_cancel₀ (by exact_mod_cast (u i).ne'),one_smul]

end
end Birrell.Lat
