module

public import Birrell.SpectralSign
public import Birrell.Parseval

/-! Appendix B, one orthogonal letter. All columns carry the square
root of the prior. Characteristic polynomials keep zero eigenvalues
with their multiplicities, including at the singular endpoint. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Birrell
open Matrix
open scoped ComplexOrder
noncomputable section

/-- Two Hermitian matrices with equal characteristic polynomials have
the same ordered eigenvalues. Transfer the basis of the real diagonal. -/
private theorem iso_spectral {S : M 4 4} (d : Fin 4 → ℝ) (hs : S.IsHermitian)
    (hc : S.charpoly = (Matrix.diagonal fun i => (d i : ℂ)).charpoly) :
    ∃ V : unitary (M 4 4), S = spectralMat V d := by
  have hd : (Matrix.diagonal fun i => (d i : ℂ)).IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    show star (d i : ℂ) = (d i : ℂ)
    simp
  have e := (hs.eigenvalues_eq_eigenvalues_iff hd).mpr hc
  refine ⟨hs.eigenvectorUnitary * star hd.eigenvectorUnitary, ?_⟩
  let A : M 4 4 := hs.eigenvectorUnitary
  let B : M 4 4 := hd.eigenvectorUnitary
  change S = A * Bᴴ * (Matrix.diagonal fun i => (d i : ℂ)) * (A * Bᴴ)ᴴ
  rw [conjTranspose_mul,conjTranspose_conjTranspose, ← Matrix.mul_assoc, Matrix.mul_assoc A, Matrix.mul_assoc A]
  change S = A * ((hd.eigenvectorUnitary : M 4 4)ᴴ *
    (Matrix.diagonal fun i => (d i : ℂ)) * hd.eigenvectorUnitary) * Aᴴ
  rw [spectral_diag hd, ← e]
  exact spectral_rep hs

/-- For half-weighted columns the unit-diagonal Gram has eigenvalues
four times those of the mean. Includes rank-deficient families. -/
theorem gram_from_diagonal_mean {A : M 4 4} {d : Fin 4 → ℝ}
    (h : A * Aᴴ = Matrix.diagonal fun i => (d i : ℂ)) :
    (Aᴴ * A).PosSemidef ∧ ∃ V : unitary (M 4 4),
      Aᴴ * A = spectralMat V d ∧
      (4 : ℂ) • (Aᴴ * A) = spectralMat V (fun i => 4*d i) := by
  have hp := posSemidef_conjTranspose_mul_self A
  obtain ⟨V,hV⟩ := iso_spectral d hp.isHermitian (by rw [Matrix.charpoly_mul_comm,h])
  refine ⟨hp,V,hV,?_⟩
  rw [hV,spectralMat,spectralMat,← Matrix.smul_mul,← Matrix.mul_smul]
  have e : (4 : ℂ) • Matrix.diagonal (fun i => (d i : ℂ)) =
      Matrix.diagonal (fun i => (↑(4*d i) : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [e]

private def isoGram (u : ℂ) : M 4 4 :=
  !![1/4, 0, 0, 0; 0, 1/4, u/4, u/4; 0, u/4, 1/4, u/4; 0, u/4, u/4, 1/4]

private def isoFrame (a b c : ℝ) : M 4 4 :=
  !![0, a, a, a; 0, -2*(b : ℂ), b, b; 0, 0, c, -(c : ℂ); 1/2, 0, 0, 0]

private theorem iso_realisation {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    let u := 2*q-1/2
    let r := (1-u)/4
    ∃ A : M 4 4, Aᴴ * A = isoGram u ∧
      A * Aᴴ = Matrix.diagonal (fun i => ((![q,r,r,1/4] i : ℝ) : ℂ)) := by
  let r := (1-(2*q-1/2))/4
  have h : 0 ≤ r := by unfold r; linarith
  have sq (s : ℝ) (hs : 0 ≤ s) : (Real.sqrt s : ℂ)^2 = (s : ℂ) := by
    exact_mod_cast Real.sq_sqrt hs
  have ha := sq (q/3) (by positivity)
  have hb := sq (r/6) (by positivity)
  have hc := sq (r/2) (by positivity)
  have two : starRingEnd ℂ 2 = 2 := by
    rw [show (2 : ℂ) = 1+1 by norm_num,map_add,map_one]
  refine ⟨isoFrame (Real.sqrt (q/3)) (Real.sqrt (r/6)) (Real.sqrt (r/2)), ?_, ?_⟩
  all_goals
    generalize Real.sqrt (q/3) = a at ha ⊢
    generalize Real.sqrt (r/6) = b at hb ⊢
    generalize Real.sqrt (r/2) = c at hc ⊢
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, isoFrame, isoGram, diagonal_apply, two] <;>
      ring_nf <;> simp only [ha,hb,hc] <;> norm_num [r] <;> ring

private def isoSign (j : Fin 3) : M 4 4 :=
  Matrix.diagonal (![![1,1,-1,-1],![1,-1,1,-1],![1,-1,-1,1]] j)

private theorem iso_signed (A : M 4 4) (j : Fin 3) :
    walsh (colOuter A A) j = A * isoSign j * Aᴴ := by
  ext i k
  fin_cases j <;> simp [walsh,colOuter,isoSign,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

private theorem iso_det (u z : ℂ) (j : Fin 3) :
    ((scalar (Fin 4)) z - isoSign j * isoGram u).det =
      (z-1/4)*(z+(1-u)/4)*(z^2 + u/4*z - (1-u)*(1+2*u)/16) := by
  rw [det_succ_row_zero]
  fin_cases j <;>
    simp [Fin.sum_univ_succ,isoSign,isoGram,scalar_apply,diagonal_apply,
      Matrix.det_fin_three] <;> ring

private theorem iso_eigenvalues {u : ℝ} (hlo : -1/2 ≤ u) (hhi : u ≤ 0) :
    ∃ x y : ℝ, x+y = -u ∧ x*y = -(1-u)*(1+2*u) := by
  let z := Real.sqrt (u^2+4*(1-u)*(1+2*u))
  have h : z^2 = u^2+4*(1-u)*(1+2*u) := by
    have h₁ : 0 ≤ 1-u := by linarith
    have h₂ : 0 ≤ 1+2*u := by linarith
    apply Real.sq_sqrt
    positivity
  refine ⟨(-u+z)/2,(-u-z)/2,by ring,?_⟩
  linear_combination -1/4*h

private theorem iso_charpoly (A : M 4 4) {u x y : ℝ}
    (hg : Aᴴ * A = isoGram u) (hs : x+y = -u) (hp : x*y = -(1-u)*(1+2*u))
    (j : Fin 3) :
    (walsh (colOuter A A) j).charpoly =
      (Matrix.diagonal fun i => ((![1/4,-((1-u)/4),x/4,y/4] i : ℝ) : ℂ)).charpoly := by
  rw [iso_signed,Matrix.mul_assoc,Matrix.charpoly_mul_comm,Matrix.mul_assoc,hg,
    Matrix.charpoly_diagonal]
  apply Polynomial.funext
  intro z
  have he : (x : ℂ)+y = -(u : ℂ) := by exact_mod_cast hs
  have hf : (x : ℂ)*y = -(1-(u : ℂ))*(1+2*u) := by exact_mod_cast hp
  have pair : z^2 + (u : ℂ)/4*z - (1-u)*(1+2*u)/16 =
      (z-x/4)*(z-y/4) := by
    linear_combination (z/4)*he - 1/16*hf
  rw [Matrix.eval_charpoly,iso_det,pair]
  simp [Fin.prod_univ_succ]
  ring

/-- Isolated-letter construction (B8), including all three signed
spectra. The displayed columns are scaled by one half throughout. -/
theorem B8_family {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    let u := 2*q-1/2
    let r := (1-u)/4
    ∃ A : M 4 4, (∀ i, (Aᴴ * A) i i = 1/4) ∧
      (∀ i : Fin 3, (Aᴴ * A) 0 i.succ = 0) ∧
      (∀ i l : Fin 3, i ≠ l → (Aᴴ * A) i.succ l.succ = (↑u : ℂ)/4) ∧
      A * Aᴴ = Matrix.diagonal (fun i => ((![q,r,r,1/4] i : ℝ) : ℂ)) ∧
      ∀ j, ∃ (V : unitary (M 4 4)) (x y : ℝ),
        x+y = -u ∧ x*y = -(1-u)*(1+2*u) ∧
        walsh (colOuter A A) j = spectralMat V ![1/4,-r,x/4,y/4] := by
  let u := 2*q - 1/2
  obtain ⟨A,hg,hm⟩ := iso_realisation lo hi
  obtain ⟨x,y,hs,hp⟩ := iso_eigenvalues (u:=u)
    (by unfold u; linarith) (by unfold u; linarith)
  refine ⟨A,?_,?_,?_,hm,?_⟩
  · rw [hg]; intro i; fin_cases i <;> rfl
  · rw [hg]; intro i; fin_cases i <;> rfl
  · rw [hg]; intro i l hil; fin_cases i <;> fin_cases l <;> first | rfl | contradiction
  · intro j
    have h : (walsh (colOuter A A) j).IsHermitian := by
      rw [iso_signed]
      apply Matrix.isHermitian_mul_mul_conjTranspose
      apply Matrix.isHermitian_diagonal_iff.mpr
      intro i
      fin_cases i <;> fin_cases j <;> simp [IsSelfAdjoint]
    obtain ⟨V,hV⟩ := iso_spectral _ h (iso_charpoly A hg hs hp j)
    exact ⟨V,x,y,hs,hp,hV⟩

end
end Birrell
