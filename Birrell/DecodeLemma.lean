module

public import Birrell.DecodeTransport
public import Birrell.DecodeSplit
public import Birrell.PairBound

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {q a b : ℝ} {A : M 4 4} {V : unitary (M 4 4)}

theorem gram_bound (ha : WeightedFour A) (ho : Ordered q a b)
    (he : Aᴴ*A = spectralMat V (spec q a b)) :
    (a^2+b^2)/32 ≤ gap A q ∧
    (gap A q = 0 ↔ a = 0 ∧ b = 0) ∧
    ∀ j i l, i ≠ l → signD j i = signD j l →
      |overlap A i l + 4*(1-q)*q - (bias A j)^2| ≤ 11*(1-2*q)*Real.sqrt (a^2+b^2) := by
  obtain ⟨T,ht,e,f⟩ := transport ho.nn he
  have hx : WeightedFour (frame V (spec q a b)) := by
    rw [diag_weighted,frame_gram V ho.nn,← he]
    exact diag_weighted.mp ha
  have h := frame_split ho hx (frame_mean V ho.nn) (frame_norm V ho.nn)
  rw [show gap (frame V (spec q a b)) q = gap A q by simp only [gap,same_bias ht e f]] at h
  obtain ⟨r,z⟩ := pair_recovery ho (diag_weighted.mp ha) V he (by nlinarith) (column_sign A)
  exact ⟨h,⟨fun t => by constructor <;> nlinarith [sq_nonneg a,sq_nonneg b],fun t => z t.1 t.2⟩,r⟩

theorem sqrt_gram {G : M 4 4} (hg : G.PosSemidef) : (CFC.sqrt G)ᴴ * CFC.sqrt G = G := by
  have h : (CFC.sqrt G).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  rw [h.isHermitian.eq,CFC.sqrt_mul_sqrt_self _ hg.nonneg]

def beta (G : M 4 4) := bias (CFC.sqrt G)

theorem beta_eq {G : M 4 4} (_hg : G.PosSemidef) (j) :
    beta G j = traceNorm (CFC.sqrt G * Matrix.diagonal (fun i => (signD j i : ℂ)) * CFC.sqrt G) := by
  have h : (CFC.sqrt G).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have e (X : M 4 4) : walsh (colOuter X X) j =
      X * Matrix.diagonal (fun i => (signD j i : ℂ)) * Xᴴ := by
    ext u v
    fin_cases j <;> simp [walsh,colOuter,signD,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
  rw [beta,bias,e,h.isHermitian.eq]

/-- Paper 1 Lemma 1. Every PSD Gram with the required diagonal admits
the ordering below, including singular matrices and spectral ties. -/
theorem lemma1 {G : M 4 4} (hg : G.PosSemidef) (hn : ∀ i, G i i = 1/4) :
    ∃ (q a b : ℝ) (V : unitary (M 4 4)), Ordered q a b ∧ G = spectralMat V (spec q a b) ∧
    (a^2+b^2)/32 ≤ S q - ∑ j, (beta G j)^2 ∧
    (S q - (∑ j, (beta G j)^2) = 0 ↔ a = 0 ∧ b = 0) ∧
    ∀ j i l, i ≠ l → signD j i = signD j l →
      |16*Complex.normSq (G i l) + 4*(1-q)*q - (beta G j)^2| ≤
        11*(1-2*q)*Real.sqrt (a^2+b^2) := by
  have ha := (diag_weighted (A := CFC.sqrt G)).mpr (by rw [sqrt_gram hg]; exact hn)
  obtain ⟨q,a,b,V,ho,he⟩ := gram_spectrum ha
  have t := gram_bound ha ho he
  rw [sqrt_gram hg] at he
  refine ⟨q,a,b,V,ho,he,?_⟩
  simpa only [gap,beta,overlap,sqrt_gram hg] using t

end
end Birrell.Decode
