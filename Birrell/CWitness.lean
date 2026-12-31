module
public import Birrell.CWitnessMatrix
public import Birrell.CWitnessSlope
public import Birrell.PairBoundDet
public import Birrell.DecodeSign

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Birrell.CWitness
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section

def G (v a c : ℂ) : M 4 4 :=
  let z := (13+77*v)/1072
  let w := (13-77*v)/1072
  !![1/4,7*a*c,7*a*c,7*a*c;
     7*a*c,1/4,z,w;
     7*a*c,w,1/4,z;
     7*a*c,z,w,1/4]

variable {v a c d : ℂ}

theorem Params.gram (h : Params v a c d) : (X v a c d)ᴴ * X v a c d = G v a c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [X,G,Matrix.mul_apply,Fin.sum_univ_succ,Complex.star_def,map_ofNat,
      h.sa,h.sv,h.sc,h.sd] <;>
    ring_nf <;> norm_num [h.vv,h.aa,h.cc,h.dd] <;> ring

def sign (j : Fin 3) : M 4 4 :=
  Matrix.diagonal (![![1,1,-1,-1],![1,-1,1,-1],![1,-1,-1,1]] j)

theorem signed (A : M 4 4) (j : Fin 3) :
    walsh (colOuter A A) j = A * sign j * Aᴴ := by
  ext i k
  fin_cases j <;> simp [walsh,colOuter,sign,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem Params.determinant (h : Params v a c d) (j : Fin 3) :
    (walsh (colOuter (X v a c d) (X v a c d)) j).det = 4925853/48122080000 := by
  have hs : (sign j).det = 1 := by
    rw [sign, Matrix.det_diagonal]
    fin_cases j <;> norm_num [Fin.prod_univ_succ]
  rw [signed,Matrix.det_mul,Matrix.det_mul,hs,mul_one,← Matrix.det_mul,h.mean_eq,
    Matrix.det_succ_row_zero]
  norm_num [mean,Fin.sum_univ_succ,Matrix.det_fin_three]
  ring_nf
  norm_num [h.cc,h.dd]

theorem Params.second (h : Params v a c d) (j : Fin 3) :
    let W := walsh (colOuter (X v a c d) (X v a c d)) j
    (W*W).trace = 722653/4020000 := by
  dsimp only
  rw [signed,← Matrix.mul_assoc,trace_mul_comm _ (X v a c d)ᴴ]
  simp only [← Matrix.mul_assoc,h.gram]
  rw [Matrix.mul_assoc _ (X v a c d)ᴴ,h.gram]
  fin_cases j <;>
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply] <;>
    norm_num [Fin.sum_univ_succ,sign,G] <;>
    ring_nf <;> norm_num [h.cc,h.aa,h.vv]

end
end Birrell.CWitness

namespace Birrell.Decode
open Matrix CWitness
open scoped MatrixOrder ComplexOrder
noncomputable section

theorem AppendixC_witness :
    ∃ (ρ : Fin 4 → M 4 4) (P : M 4 4) (E F : Fin 3 → M 4 4) (L : Fin 4 → M 4 4),
      (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧ paperCost P ρ = eStar ∧
      (∀ j, BinaryEffects (E j) (F j)) ∧ pStar ≤ paperSuccess ρ E F ∧
      NullExclusion L ∧ matchLoss ρ L = 0 := by
  obtain ⟨v,a,c,d,h⟩ := params_exist
  let A := X v a c d
  obtain ⟨E,F,he,hs⟩ := (optimal_score h.gram_eq).1
  obtain ⟨hp,hr,hcost⟩ := h.plane_ok
  refine ⟨letters4 A,plane (c*d),E,F,CWitness.D v, fun i => (letters4_pure h.gram_eq i).1,
    hp,hr,hcost,he,?_,h.exclude⟩
  rw [hs]
  have lo (j : Fin 3) :
      Real.sqrt (2*(722653/4020000) + 8*Real.sqrt (4925853/48122080000)) ≤ bias A j := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨bias_nn A j,?_⟩
    have b := pair_det_lower h.gram_eq j
    dsimp only at b
    have t := h.second j
    dsimp only at t
    rw [t,h.determinant] at b
    unfold bias A
    norm_num at b ⊢
    exact b
  unfold pStar
  rw [Fin.sum_univ_three]
  unfold A at lo
  linarith only [lo 0,lo 1,lo 2]

end
end Birrell.Decode
