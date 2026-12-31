module

public import Birrell.LatData
public import Birrell.LatAxis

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

def north : M 2 2 := !![1,0;0,0]

theorem northP : IsStarProjection north := by
  constructor
  · change north*north=north
    ext i j;fin_cases i <;> fin_cases j <;> simp [north,Matrix.mul_apply,Fin.sum_univ_two]
  · change northᴴ=north
    ext i j;fin_cases i <;> fin_cases j <;> simp [north]

structure Axis (P : Mat) (σ : Fin 4 → Mat) (z : ℝ) (T : M d 2) : Prop where
  col : Tᴴ*T = 1
  row : T*Tᴴ = P
  lo : 0 ≤ z
  equal : ∀ j : Fin 3, ((Tᴴ*σ j.succ*T) 0 0).re = (1+z)/2

theorem insideR (h : Projected ρ P σ t q) (i) : σ i * P = σ i :=
  right_fixed (h.normed i).1.isHermitian h.plane.isSelfAdjoint (h.inside i)

theorem coordinates (h : Projected ρ P σ t q) :
    ∃ z T, Axis P σ z T := by
  obtain ⟨T,a,b⟩ := frame h.plane h.rank
  let B := fun j : Fin 3 => Tᴴ*σ j.succ*T
  have tr (j) : (B j).trace = 1 := by
    unfold B
    rw [trace_mul_cycle,b,h.inside,(h.normed _).2]
  obtain ⟨V,r,s,u,l,v⟩ := oriented B tr
  refine ⟨2*r-1,T*V,?_,?_,by linarith,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ,a,Matrix.one_mul,s]
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc T,u,Matrix.mul_one,b]
  · intro j
    have w := v j
    unfold B at w
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ,
      Matrix.mul_assoc Vᴴ,w]
    ring

variable {z : ℝ} {T : M d 2}
theorem axis_state (h : Projected ρ P σ t q) (a : Axis P σ z T) (i) :
    Density (Tᴴ*σ i*T) ∧ (Tᴴ*σ i*T)*(Tᴴ*σ i*T) = Tᴴ*σ i*T := by
  refine ⟨⟨(h.normed i).1.conjTranspose_mul_mul_same T,?_⟩,?_⟩
  · rw [trace_mul_cycle,a.row,h.inside,(h.normed _).2]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (Tᴴ*σ i) T,a.row,
      Matrix.mul_assoc Tᴴ,insideR h,Matrix.mul_assoc Tᴴ,h.pureS]

theorem axis_effect (_h : Projected ρ P σ t q) (a : Axis P σ z T) :
    ∃ N : Mat, IsStarProjection N ∧ N.trace=1 ∧ P*N=N ∧
      ∀ j : Fin 3, (N*σ j.succ).trace.re = (1+z)/2 := by
  let N := T*north*Tᴴ
  have n : north*north=north := northP.isIdempotentElem
  refine ⟨N,⟨?_,?_⟩,?_,?_,?_⟩
  · change N*N=N
    unfold N
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (T*north) Tᴴ,a.col,
      Matrix.mul_one,Matrix.mul_assoc T,n]
  · change Nᴴ=N
    unfold N
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      show northᴴ=north from northP.isSelfAdjoint,Matrix.mul_assoc]
  · rw [show N=T*north*Tᴴ by rfl,trace_mul_cycle,a.col,Matrix.one_mul]
    simp [north,trace,Fin.sum_univ_two]
  · unfold N
    rw [← a.row,Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ,← Matrix.mul_assoc Tᴴ,a.col,Matrix.one_mul,Matrix.mul_assoc]
  · intro j
    unfold N
    rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm T,Matrix.mul_assoc]
    have ev (C : M 2 2) : (north*C).trace = C 0 0 := by
      rw [trace,Fin.sum_univ_two,diag_apply,diag_apply,Matrix.mul_apply,Matrix.mul_apply]
      simp [Fin.sum_univ_two,north]
    rw [ev,a.equal]

theorem axis_hi (h : Projected ρ P σ t q) (a : Axis P σ z T) : z ≤ 1 := by
  obtain ⟨N,n,_,_,e⟩ := axis_effect h a
  have s := pairing_nonneg (star_pos n.one_sub) (h.normed (Fin.succ 0)).1
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,(h.normed _).2,e,Complex.one_re] at s
  linarith

end
end Birrell.Lat
