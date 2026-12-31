module

public import Birrell.ExTilt
public import Birrell.ExWin
public import Birrell.ExMean

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology

theorem smooth_score {A : ℝ → M 4 4} (h : ∀ i j, DifferentiableAt ℝ (fun t => A t i j) 0)
    (O : Fin 3 → M 4 4) : DifferentiableAt ℝ (fun t => success O (letters4 (A t))) 0 := by
  have col (i a b) : DifferentiableAt ℝ (fun t => colOuter (A t) (A t) i a b) 0 := by
    simp only [colOuter,Matrix.of_apply]
    exact (h a i).mul (Complex.conjCLE.differentiableAt.comp 0 (h b i))
  have w (j a b) : DifferentiableAt ℝ
      (fun t => walsh (colOuter (A t) (A t)) j a b) 0 := by
    fin_cases j <;> simp [walsh] <;> fun_prop
  have r (j) : DifferentiableAt ℝ
      (fun t => response (withPrior (letters4 (A t))) O j) 0 := by
    simp only [response,letters4_prior,Matrix.trace,diag_apply,Matrix.mul_apply]
    apply Complex.reCLM.differentiableAt.comp 0 (f := fun t =>
      ∑ i, ∑ k, O j i k * walsh (colOuter (A t) (A t)) j k i)
    fun_prop
  unfold success
  fun_prop

theorem path (ν : Budget) {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    ∃ p : ℝ → ℝ, p 0 = R e ∧ DifferentiableAt ℝ p 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), strategy ν .three e (p t) (tiltLoss e t) := by
  obtain ⟨A,P,hp,hr,hd,hm,h,ev⟩ := tilt_family lo hi
  have hn := ev.self_of_nhds.1
  obtain ⟨O,ho,hs⟩ := win lo hi hn (mean_to_gram lo hi (diag_weighted.mpr hn) hm) h
  refine ⟨fun t => success O (letters4 (A t)),hs,smooth_score hd O,?_⟩
  filter_upwards [ev] with t ht
  obtain ⟨h₁,h₂,D,hD,hl⟩ := ht
  apply trial.single (c:=e) _ le_rfl
  refine ⟨4,letters4 (A t),P,O,D,fun i => (letters4_pure h₁ i).1,hp,hr,ho,
    ⟨hD.1,hD.2.1,fun _ => hD.2.2⟩,fun _ i => ?_,(full_cost h₂).symm,rfl,hl.symm⟩
  rw [h₂];linarith

theorem three_at_ceiling (ν : Budget) {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    strategy ν .three e (R e) (L3 e) := by
  obtain ⟨p,h,_,ev⟩ := path ν lo hi
  simpa [tilt_zero,h] using ev.self_of_nhds

end
end Birrell.Decode
