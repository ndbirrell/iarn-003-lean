module

public import Birrell.AttTransport
public import Birrell.MonitorHull
public import Birrell.LatRefine

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Att
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ν : Budget} {k : Count} {d : ℕ} {e c p l : ℝ}

theorem physical (h : PureTrial d ν k e c p l) : trial ν k e c p l := by
  obtain ⟨A,P,O,D,ha,hp,hr,ho,hd,hc,rfl,rfl,rfl⟩ := h
  exact ⟨d,letters A,P,O,D,fun i => (Lat.rays_valid ha i).1,hp,hr,ho,hd,hc,rfl,rfl,rfl⟩

theorem column_cost (P : M d d) (A : M d 4) :
    paperCost P (letters A) = projectorCost P (A*Aᴴ) := by
  have u : meanState (letters A) = A*Aᴴ := by
    rw [← pure_mean,← prior]
    simp [meanState,withPrior,Finset.smul_sum]
  rw [paper_cost_eq,u]

/-- Choosing the new plane after compression can only decrease mean leakage. -/
theorem four {A : M d 4} {P : M d d} {O : Fin 3 → M d d} {D : Fin 4 → M d d}
    (ha : WeightedFour A) (hp : IsStarProjection P) (hr : P.rank = 2)
    (ho : ∀ j, BinaryObservable (O j)) (hd : valid k D) (e : ℝ) :
    ∃ q ≤ paperCost P (letters A),
      PureTrial 4 .mean k e q (success O (letters A)) (matchLoss (letters A) D) := by
  obtain ⟨q,a,b,V,hor,hg⟩ := gram_spectrum ha
  obtain ⟨T,ht,hx,hy⟩ := Decode.transport hor.nn hg
  have hcost := (plane_bound hor ht hp hr.le hx).1
  have hw : WeightedFour (frame V (spec q a b)) := by
    rw [diag_weighted,frame_gram V hor.nn,← hg]
    exact diag_weighted.mp ha
  obtain ⟨F,G,hf,hg',hs,hl⟩ := Att.transport ht (by rw [hx,hy] :
    Tᴴ * (T * frame V (spec q a b)) = frame V (spec q a b)) ho hd
  rw [hx] at hs hl
  refine ⟨q,by rwa [column_cost],_,J,F,G,hw,J_proj,J_rank,hf,hg',by simp,?_,hs,hl⟩
  rw [column_cost,J_cost V hor]

/-- Every convex set containing the pure records with fixed plane and readouts
also contains their mixed record. No assumption on the ranks of the states. -/
theorem average {α : Type} [Fintype α] {ρ : Fin 4 → M d d}
    {v : α → ℝ} {A : α → M d 4} (hn : ∀ i, 0 ≤ v i) (hv : ∑ x, v x = 1)
    (mix : ∀ i, withPrior ρ i = ∑ x, (v x : ℂ) • pureLetters (A x) i)
    {C : Set (ℝ × ℝ × ℝ)} (cv : Convex ℝ C)
    (P : M d d) (O : Fin 3 → M d d) (D : Fin 4 → M d d)
    (h : ∀ x, (paperCost P (letters (A x)),success O (letters (A x)),
      matchLoss (letters (A x)) D) ∈ C) :
    (paperCost P ρ,success O ρ,matchLoss ρ D) ∈ C := by
  have pc : paperCost P ρ = ∑ x, v x * paperCost P (letters (A x)) := by
    simp_rw [column_cost]
    rw [paper_cost_eq,refinement_cost hv mix]
  have ps : success O ρ = ∑ x, v x * success O (letters (A x)) := by
    have avg (j) : response (withPrior ρ) O j = ∑ x, v x * response (pureLetters (A x)) O j := by
      have z : walsh (withPrior ρ) j = ∑ x, (v x : ℂ) • walsh (pureLetters (A x)) j := by
        fin_cases j <;> simp [walsh,mix,smul_add,smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      simp [response,z,Matrix.mul_sum,trace_sum,Complex.re_sum]
    simp only [success,prior,avg,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hv,one_mul,
      ← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
    rw [Finset.sum_comm]
  have pl : matchLoss ρ D = ∑ x, v x * matchLoss (letters (A x)) D := by
    have u (i) : ρ i = ∑ x, (v x:ℂ) • letters (A x) i := by
      have s := congrArg (fun B : M d d => (4:ℂ) • B) (mix i)
      simp only [withPrior,smul_smul,Finset.smul_sum] at s
      norm_num at s
      simpa only [letters,smul_smul,mul_comm (4:ℂ)] using s
    simp only [matchLoss,u,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum,
      smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Finset.mul_sum]
    rw [Finset.sum_comm]
  have hh := cv.sum_mem (fun i _ => hn i) hv (fun i _ => h i)
  rw [pc,ps,pl]
  convert hh using 1
  exact Prod.ext (by rw [Prod.fst_sum];rfl)
    (Prod.ext (by rw [Prod.snd_sum,Prod.fst_sum];rfl) (by rw [Prod.snd_sum,Prod.snd_sum];rfl))

end
end Birrell.Decode.Att
