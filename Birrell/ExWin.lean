module

public import Birrell.ExFrames
public import Birrell.ExModel

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

theorem full_cost {P : M 4 4} {ρ : Fin 4 → M 4 4} {e : ℝ}
    (h : ∀ i, (P*ρ i).trace.re = 1-e) : paperCost P ρ=e := by
  rw [paperCost,Matrix.mul_sum,trace_sum,Complex.re_sum]
  simp [h];ring

theorem win {A : M 4 4} {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (hn : ∀ i,(Aᴴ*A) i i=1/4) (hg : ∃ V, Aᴴ*A=spectralMat V (spec e 0 0))
    (ho : ∀ j : Fin 3, overlap A 0 j.succ=(1-2*e)^2/3) :
    ∃ O, (∀ j, BinaryObservable (O j)) ∧ success O (letters4 A) = R e := by
  choose O hs using column_sign A
  obtain ⟨V,he⟩ := hg
  have eq : response (withPrior (letters4 A)) O = bias A := by
    rw [letters4_prior]
    exact funext fun j => (hs j).optimal
  refine ⟨O,fun j => (hs j).observable,?_⟩
  have b (j) : bias A j = C e := by
    have t := (frame_pairs lo hi (diag_weighted.mpr hn) he).2 j 0 j.succ
      (by fin_cases j <;> decide) (by fin_cases j <;> rfl)
    rw [ho] at t
    have h := C_sq lo hi
    unfold S at h
    nlinarith [bias_nn A j,C_pos lo hi]
  rw [success,eq]
  simp [b,R]
  ring

theorem four_perfect (ν : Budget) {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    strategy ν .four e (R e) 0 := by
  let z := Real.sqrt (1/3)
  let t := Real.sqrt (1/2)
  have hz : z^2=1/3 := Real.sq_sqrt (by norm_num)
  have ht : t^2=1/2 := Real.sq_sqrt (by norm_num)
  obtain ⟨A,P,hn,hp,hr,hc,hg,⟨a,b,hform⟩,h⟩ := witness_linear (x:=z) (y:=z) (z:=z)
    lo hi (by linarith)
  obtain ⟨O,ho,hs⟩ := win lo hi hn hg (fun j => by
    rw [h,show ![z,z,z] j=z by fin_cases j <;> rfl,hz]; ring)
  let U := frameK t (-t) 0
  have hu : Uᴴ=U := (frameK_herm _ _ _).eq
  have sq : U*U=1 := frameK_inv (by linarith)
  have vanish (i : Fin 4) : (Uᴴ*A) i i=0 := by
    rw [hu,hform,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one]
    fin_cases i <;> simp [U,frameK] <;> ring_nf <;> simp [Complex.I_sq]
  have loss : matchLoss (letters4 A) (pureLetters U) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have v : (ray U i)ᴴ*ray A i=0 := by
      ext x y : 2
      simpa [Matrix.mul_apply,ray] using vanish i
    change ((pureLetters U i) * ((4:ℂ) • pureLetters A i)).trace.re=0
    rw [ray_outer,ray_outer,Matrix.mul_smul,Matrix.mul_assoc,← Matrix.mul_assoc (ray U i)ᴴ,
      v,Matrix.zero_mul,Matrix.mul_zero,smul_zero,trace_zero,Complex.zero_re]
  apply trial.single (c:=e) _ le_rfl
  refine ⟨4,letters4 A,P,O,pureLetters U,fun i => (letters4_pure hn i).1,
    hp,hr,ho,⟨fun i => ?_,by rw [pure_mean,hu,sq],by simp⟩,fun _ i => ?_,
    (full_cost hc).symm,hs.symm,loss.symm⟩
  · rw [ray_outer]; exact posSemidef_self_mul_conjTranspose _
  · rw [hc];linarith

end
end Birrell.Decode
