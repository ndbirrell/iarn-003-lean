module
public import Birrell.DecodeWitness
public import Birrell.PriceDomain

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Birrell.Decode
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Tilt

/-- The zeroth column is the omitted letter. The last three columns have a
cyclic orbit, with Fourier modes in the first, middle and last rows. -/
def X (v s r a b c d : ℂ) : M 4 4 :=
  !![0,a*s/2,a*s*(v-1)/4,a*s*(-v-1)/4;
     r/2,b*s/2,b*s/2,b*s/2;
     c/2,-c*s/2,-c*s/2,-c*s/2;
     0,d*s/2,d*s*(-v-1)/4,d*s*(v-1)/4]

def P : M 4 4 := Matrix.diagonal ![1,1,0,0]

theorem plane : IsStarProjection P ∧ P.rank = 2 := by
  have h : IsStarProjection P := by
    constructor
    · change P * P = P
      rw [P, diagonal_mul_diagonal]
      congr 1
      funext i
      fin_cases i <;> norm_num
    · change Pᴴ = P
      simp [P]
      intro i
      fin_cases i <;> simp
  refine ⟨h,?_⟩
  have eq := projection_rank_trace h
  have ht : P.trace = 2 := by norm_num [P,Matrix.trace,Fin.sum_univ_succ]
  rw [ht] at eq
  norm_num at eq
  exact_mod_cast eq.symm

structure Wave (v s : ℂ) : Prop where
  sv : (starRingEnd ℂ) v = -v
  ss : (starRingEnd ℂ) s = s
  vv : v^2 = -3
  sq : s^2 = 1/3

structure Params (v s r a b c d : ℂ) (e t : ℝ) : Prop extends Wave v s where
  sr : (starRingEnd ℂ) r = r
  sa : (starRingEnd ℂ) a = a
  sb : (starRingEnd ℂ) b = b
  sc : (starRingEnd ℂ) c = c
  sd : (starRingEnd ℂ) d = d
  rr : r^2 = 1-e
  aa : a^2 = 2*(1-e)-t
  bb : b^2 = 1-e+t
  cc : c^2 = e
  dd : d^2 = 2*e

variable {v s r a b c d : ℂ} {e t : ℝ}

theorem Params.gram (h : Params v s r a b c d e t) (i) :
    let A := X v s r a b c d
    (Aᴴ * A) i i = 1/4 := by
  fin_cases i <;>
    norm_num [X,Matrix.mul_apply,Fin.sum_univ_succ,Complex.star_def,map_ofNat,h.sa,h.sv,h.sr,
      h.sb,h.sc,h.sd,h.ss] <;>
    ring_nf <;> norm_num [h.vv,h.sq,h.aa,h.bb,h.cc,h.dd,h.rr] <;> ring

theorem Params.cost (h : Params v s r a b c d e t) (i) :
    (P * letters4 (X v s r a b c d) i).trace.re = 1-e := by
  have eq : (P * letters4 (X v s r a b c d) i).trace = 1-e := by
    fin_cases i <;>
      norm_num [X,P,letters4,colOuter,Matrix.trace,Fin.sum_univ_succ,Complex.star_def,
        map_ofNat,h.sa,h.sv,h.sr,h.sb,h.sc,h.sd,h.ss] <;>
      ring_nf <;> norm_num [h.vv,h.sq,h.aa,h.bb,h.cc,h.dd,h.rr] <;> ring
  rw [eq]; simp

theorem Params.mean (h : Params v s r a r c d e 0) :
    let A := X v s r a r c d
    A * Aᴴ = Matrix.diagonal (fun i => (spec e 0 0 i : ℂ)) := by
  dsimp only
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    norm_num [X,spec,Matrix.mul_apply,Fin.sum_univ_succ,Complex.star_def,map_ofNat,h.sa,h.sv,h.sr,
      h.sc,h.sd,h.ss] <;>
    ring_nf <;> norm_num [h.vv,h.sq,h.aa,h.cc,h.dd,h.rr] <;> ring

theorem Params.pair (h : Params v s r a r c d e 0) (j : Fin 3) :
    overlap (X v s r a r c d) 0 j.succ = (1-2*e)^2/3 := by
  let A := X v s r a r c d
  have g : (Aᴴ*A) 0 j.succ = (↑(1-2*e : ℝ):ℂ) * s / 4 := by
    fin_cases j <;>
      norm_num [A,X,Matrix.mul_apply,Fin.sum_univ_succ,Complex.star_def,map_ofNat,h.sr,h.sc] <;>
      ring_nf <;> norm_num [h.cc,h.rr] <;> ring
  have n : Complex.normSq s = 1/3 := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self,h.ss,←pow_two,h.sq]
    norm_num
  change 16*Complex.normSq ((Aᴴ*A) 0 j.succ) = _
  rw [g, map_div₀, map_mul, Complex.normSq_ofReal, n]
  norm_num
  ring

end Tilt
end
end Birrell.Decode
