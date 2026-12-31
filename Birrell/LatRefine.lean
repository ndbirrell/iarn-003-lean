module

public import Birrell.LatProject
public import Birrell.FourFit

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

def rays (A : M d 4) (i : Fin 4) := (4:ℂ) • pureLetters A i

theorem rays_prior (A : M d 4) : withPrior (rays A) = pureLetters A := by
  funext i
  norm_num [withPrior,rays,smul_smul]

theorem rays_valid {A : M d 4} (ha : WeightedFour A) (i) : Ray (rays A i) := by
  let v : M d 1 := of fun a _ => 2*A a i
  have e : rays A i = v*vᴴ := by
    ext a b
    simp [rays,pureLetters,v,Matrix.mul_apply];ring
  rw [e]
  apply ray_outer
  rw [← e,rays,trace_smul,smul_eq_mul,weighted_trace ha];norm_num

variable {γ : ℝ}

def PureBound (d : ℕ) (γ : ℝ) (C : Set (ℝ × ℝ)) :=
  ∀ (ρ : Fin 4 → M d d) (P : M d d) (E F : Fin 3 → M d d) (D : Fin 4 → M d d),
    (∀ i, Ray (ρ i)) → IsStarProjection P → P.rank = 2 →
    (∀ j, BinaryEffects (E j) (F j)) → NullExclusion D →
    (paperCost P ρ,paperSuccess ρ E F-γ*matchLoss ρ D) ∈ C

/-- Refinement keeps the plane and all readouts fixed. Both coordinates
of the game point average with the same finite lottery. -/
theorem lift_pure {C : Set (ℝ × ℝ)} (cv : Convex ℝ C) (a : PureBound d γ C) :
    rankPairs (game d γ) 2 ⊆ C := by
  apply convexHull_min _ cv
  intro x hx
  obtain ⟨ρ,P,E,F,D,h,p,r,o,l,rfl⟩ := singleRank_iff.mp hx
  obtain ⟨w,A,n,v,ha,m⟩ := simultaneous_refinement h
  let R := fun i => rays (A i)
  have mix (i) : ρ i = ∑ j, (w j:ℂ) • R j i := by
    have u := congrArg (fun B : Mat => (4:ℂ) • B) (m i)
    simp only [withPrior,smul_smul,Finset.smul_sum] at u
    norm_num at u
    simpa only [R,rays,smul_smul,mul_comm (4:ℂ)] using u
  have pc : paperCost P ρ = ∑ j, w j * paperCost P (R j) := by
    have s := refinement_cost v m P
    have b (j) : meanState (R j) = A j * (A j)ᴴ := by
      rw [← pure_mean,← rays_prior]
      simp [R,meanState,withPrior,Finset.smul_sum]
    simp_rw [← b] at s
    simpa only [meanState,cost_of_mean] using s
  have ps : paperSuccess ρ E F = ∑ j, w j * paperSuccess (R j) E F := by
    rw [paper_success_eq,refinement_score m]
    exact Finset.sum_congr rfl (fun j _ => by rw [paper_success_eq,binarySuccess];unfold R;rw [rays_prior])
  have pl : matchLoss ρ D = ∑ j, w j * matchLoss (R j) D := by
    simp only [matchLoss,mix,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum,
      smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Finset.mul_sum]
    rw [Finset.sum_comm]
  let f := fun j => (paperCost P (R j),paperSuccess (R j) E F-γ*matchLoss (R j) D)
  have u : ∑ j, w j • f j ∈ C := cv.sum_mem (fun j _ => n j) v
    (fun j _ => a _ P E F D (rays_valid (ha j)) p r o l)
  convert u using 1
  apply Prod.ext
  · rw [Prod.fst_sum];exact pc
  · simp only [f,Prod.snd_sum,ps,pl,Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      change _ = w i * (paperSuccess (R i) E F - γ * matchLoss (R i) D)
      ring

end
end Birrell.Lat
