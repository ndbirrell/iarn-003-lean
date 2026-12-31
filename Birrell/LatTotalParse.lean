module

public import Birrell.LatData
public import Birrell.Parseval
public import Birrell.PriceDomain

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


variable {d : ℕ}
local notation "Mat" => M d d
variable {ρ σ : Fin 4 → M d d} {P : M d d} {t : Fin 4 → ℝ} {q r : ℝ}

theorem parse_part (A : Fin 4 → Mat) :
    ∑ j, sqF (part A j) = (∑ i, sqF (A i))/4 - sqF (avg A) := by
  simp only [part,avg,show (1/4:ℂ) = (((1:ℝ)/4:ℝ):ℂ) by norm_num,sqF_scale,
    ← Finset.mul_sum,walsh_parseval]
  ring

theorem parse_sigma (h : Projected ρ P σ t q) (rs : 2*sqF (avg σ) = 1+r^2) :
    (∑ j, 2*sqF (part σ j)) = 1-r^2 := by
  have a (i : Fin 4) : sqF (σ i)=1 := by
    rw [sqF,hs,(h.normed i).1.isHermitian.eq,h.pureS,(h.normed i).2,Complex.one_re]
  rw [← Finset.mul_sum,parse_part]
  norm_num [a]
  linarith

private theorem splitF (h : IsStarProjection P) (A : Mat) :
    sqF (A*(1-P)) = sqF A - sqF (A*P) := by
  have e {Q : Mat} (k : IsStarProjection Q) :
      sqF (A*Q) = (Q * (Aᴴ*A)).trace.re := by
    rw [sqF,hs,conjTranspose_mul,show Qᴴ=Q from k.isSelfAdjoint,
      ← Matrix.mul_assoc,trace_mul_comm (Q*Aᴴ*A) Q,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,show Q*Q=Q from k.isIdempotentElem,Matrix.mul_assoc]
  rw [e h,e h.one_sub,Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re]
  rfl

private theorem single (h : Projected ρ P σ t q) (i : Fin 4) :
    2*sqF (P*ρ i*P) + 8*sqF (P*ρ i*(1-P)) = 2+4*t i - 6*t i^2 := by
  have a : sqF (σ i)=1 := by
    rw [sqF,hs,(h.normed i).1.isHermitian.eq,h.pureS,(h.normed i).2,Complex.one_re]
  have b : sqF (P*ρ i) = 1 - t i := by
    rw [sqF,hs,conjTranspose_mul,show Pᴴ=P from h.plane.isSelfAdjoint,
      (h.dens i).1.isHermitian.eq,← Matrix.mul_assoc,Matrix.mul_assoc (ρ i) P P,
      show P*P=P from h.plane.isIdempotentElem,trace_mul_comm (ρ i * P) (ρ i),
      ← Matrix.mul_assoc,h.pureR,trace_mul_comm (ρ i) P]
    have w := h.exterior i
    rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,(h.dens i).2,Complex.one_re] at w
    linarith
  rw [splitF h.plane,b,h.compress,sqF_scale,a]
  ring

private theorem blocks (A : Fin 4 → Mat) (P Q : Mat) (j : Fin 3) :
    part (fun i => P*A i*Q) j = P*part A j*Q := by
  fin_cases j <;> simp [part,walsh,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul]

theorem blocks_total (h : Projected ρ P σ t q) :
    let U := fun j => 2*sqF (P*part ρ j*P)+8*sqF (P*part ρ j*(1-P))
    (∑ j,U j) ≤ 2+4*q-6*q^2 - 2*sqF (avg σ - avg (tint t σ)) := by
  let A := fun i => P * ρ i * P
  let B := fun i => P * ρ i * (1-P)
  have c : avg A = avg σ - avg (tint t σ) := by
    simp only [avg,A,h.compress,tint,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,
      Finset.sum_sub_distrib,smul_sub]
  have j : (∑ i, (2*sqF (A i)+8*sqF (B i))) = ∑ i, (2+4*t i-6*t i^2) :=
    Finset.sum_congr rfl fun i _ => single h i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h.cost] at j
  have bound : 4*q^2 ≤ ∑ i, t i^2 := by
    have s := Finset.sum_nonneg (s:=Finset.univ) fun i _ => sq_nonneg (t i-q)
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,h.cost] at s
    norm_num at s
    linarith
  norm_num at j
  change (∑ j, (2*sqF (P*part ρ j*P)+8*sqF (P*part ρ j*(1-P)))) ≤ _
  simp only [← blocks,Finset.sum_add_distrib,← Finset.mul_sum,parse_part]
  change 2*((∑ i, sqF (A i))/4-sqF (avg A)) + 8*((∑ i, sqF (B i))/4-sqF (avg B)) ≤ _
  rw [c]
  linarith only [j,bound,frob_nn (avg B)]

end
end Birrell.Lat
