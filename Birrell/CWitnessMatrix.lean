module
public import Birrell.ComparisonDecoder
public import Birrell.PriceDomain
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Birrell.CWitness
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section

/-- Half-amplitude columns and Fourier exclusion coordinates. -/
def X (v a c d : ℂ) : M 4 4 :=
  !![0, 9*a, 9*a*(v-1)/2, 9*a*(-v-1)/2;
     c, 7*a, 7*a, 7*a;
     0, 2*a, a*(-v-1), a*(v-1);
     d, 0, 0, 0]

def mean (x : ℂ) : M 4 4 :=
  !![243/536,0,0,0; 0,24005999/49245000,0,x; 0,0,3/134,0; 0,x,0,6757/183750]

def plane (x : ℂ) : M 4 4 :=
  !![1,0,0,0; 0,23021099/23847075,0,13400/6489*x; 0,0,0,0;
     0,13400/6489*x,0,825976/23847075]

def rays (v : ℂ) : M 4 4 :=
  !![0,1,(v-1)/2,(-v-1)/2;
     0,-1,-1,-1;
     0,-1,(v+1)/2,(-v+1)/2;
     0,0,0,0]

def D (v : ℂ) (i : Fin 4) : M 4 4 :=
  (1/3 : ℂ) • colOuter (rays v) (rays v) i +
  if i = 1 then Matrix.single 3 3 1 else 0

structure Params (v a c d : ℂ) : Prop where
  sv : (starRingEnd ℂ) v = -v
  sa : (starRingEnd ℂ) a = a
  sc : (starRingEnd ℂ) c = c
  sd : (starRingEnd ℂ) d = d
  vv : v^2 = -3
  aa : a^2 = 1/536
  cc : c^2 = 78361/367500
  dd : d^2 = 6757/183750

theorem params_exist : ∃ v a c d, Params v a c d := by
  have e (x : ℝ) (h : 0 ≤ x) : (↑(Real.sqrt x) : ℂ)^2 = x := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt h]
  refine ⟨(↑(Real.sqrt 3) : ℂ)*Complex.I,↑(Real.sqrt (1/536)),↑(Real.sqrt (78361/367500)),
    ↑(Real.sqrt (6757/183750)),?_⟩
  constructor
  · simp
  · simp
  · simp
  · simp
  · rw [mul_pow,Complex.I_sq,e 3 (by norm_num)]; norm_num
  all_goals rw [e _ (by norm_num)]; norm_num

variable {v a c d : ℂ}

theorem Params.mean_eq (h : Params v a c d) : X v a c d * (X v a c d)ᴴ = mean (c*d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [X,mean,Matrix.mul_apply,Fin.sum_univ_succ,Complex.star_def,map_ofNat,h.sa,h.sv,h.sc,h.sd] <;>
    ring_nf <;> norm_num [h.vv,h.aa,h.cc,h.dd]

theorem Params.gram_eq (h : Params v a c d) (i) :
    ((X v a c d)ᴴ * X v a c d) i i = 1/4 := by
  fin_cases i <;>
    norm_num [X,Matrix.mul_apply,Fin.sum_univ_succ,Complex.star_def,map_ofNat,h.sa,h.sv,h.sc,h.sd] <;>
    ring_nf <;> norm_num [h.vv,h.aa,h.cc,h.dd]

theorem Params.plane_ok (h : Params v a c d) :
    IsStarProjection (plane (c*d)) ∧ (plane (c*d)).rank = 2 ∧
    paperCost (plane (c*d)) (letters4 (X v a c d)) = 71/1675 := by
  have hh : (plane (c*d))ᴴ = plane (c*d) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [plane,h.sc,h.sd,Complex.star_def,map_ofNat]
  have hs : plane (c*d) * plane (c*d) = plane (c*d) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [plane,Matrix.mul_apply,Fin.sum_univ_succ] <;>
      ring_nf <;> norm_num [h.cc,h.dd]
  have hp : IsStarProjection (plane (c*d)) := ⟨hs,hh⟩
  refine ⟨hp,?_,?_⟩
  · have ht : (plane (c*d)).trace = 2 := by norm_num [plane,Matrix.trace,Fin.sum_univ_succ]
    have eq := projection_rank_trace hp
    rw [ht] at eq
    norm_num at eq
    exact_mod_cast eq.symm
  · rw [paperCost]
    simp only [letters4,← Finset.smul_sum,sum_colOuter,h.mean_eq,Matrix.mul_smul,trace_smul,
      smul_eq_mul]
    have eq : (plane (c*d) * mean (c*d)).trace = 1604/1675 := by
      norm_num [Matrix.trace,Matrix.mul_apply,plane,mean,Fin.sum_univ_succ]
      ring_nf
      norm_num [h.cc,h.dd]
    rw [eq]
    norm_num

theorem Params.exclude (h : Params v a c d) :
    NullExclusion (D v) ∧ matchLoss (letters4 (X v a c d)) (D v) = 0 := by
  have ray (i) : (colOuter (rays v) (rays v) i).PosSemidef := by
    let B : M 4 1 := of fun k _ => rays v k i
    have e : colOuter (rays v) (rays v) i = B * Bᴴ := by
      ext; simp [B,Matrix.mul_apply,colOuter]
    rw [e]; exact posSemidef_self_mul_conjTranspose _
  have eq (i) : D v i * colOuter (X v a c d) (X v a c d) i = 0 := by
    have dot : (∑ j, star (rays v j i) * X v a c d j i) = 0 := by
      fin_cases i <;>
        norm_num [rays,X,Fin.sum_univ_succ,Complex.star_def,map_ofNat,h.sv] <;>
        ring_nf <;> norm_num [h.vv] <;> ring
    have kill : colOuter (rays v) (rays v) i * colOuter (X v a c d) (X v a c d) i = 0 := by
      ext k l
      simp only [Matrix.mul_apply, colOuter, Matrix.of_apply,Matrix.zero_apply]
      calc
        _ = rays v k i * (∑ j, star (rays v j i) * X v a c d j i) * star (X v a c d l i) := by
          simp only [Finset.mul_sum, Finset.sum_mul,mul_assoc]
        _ = 0 := by rw [dot]; simp
    rw [D, Matrix.add_mul,Matrix.smul_mul,kill,smul_zero,zero_add]
    split
    · subst i; ext k l; simp [colOuter, Matrix.mul_apply,X,Fin.sum_univ_succ,Matrix.single_apply]
    · simp
  refine ⟨⟨?_,?_,0,?_⟩,?_⟩
  · intro i
    apply PosSemidef.add ((ray i).smul (by norm_num [Complex.nonneg_iff] : (0:ℂ) ≤ 1/3))
    split
    · have h' := posSemidef_conjTranspose_mul_self (Matrix.single 3 3 1 : M 4 4)
      simpa using h'
    · exact PosSemidef.zero
  · ext k l
    fin_cases k <;> fin_cases l <;>
      norm_num [D,colOuter,rays,Fin.sum_univ_succ,Matrix.one_apply, Matrix.single_apply,
        Complex.star_def,map_ofNat,h.sv] <;> ring_nf <;> norm_num [h.vv]
  · ext k l; fin_cases k <;> simp [D,colOuter,rays]
  · simp [matchLoss,letters4,eq]

end
end Birrell.CWitness
