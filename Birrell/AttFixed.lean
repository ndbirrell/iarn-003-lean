module

public import Birrell.ExModel

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Att
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}
local notation "V" => Fin d → ℂ
local notation "S" => Fin d → Bool

private def outer (x : V) : M d d := vecMulVec x (star x)

private def signVec (s : S) : V := fun i => if s i then 1 else -1

private lemma sign_diag (s : S) (i : Fin d) : outer (signVec s) i i = 1 := by
  simp [outer, vecMulVec, signVec]; split <;> simp

private lemma sum_signs :
    (∑ s : S, outer (signVec s)) = (Fintype.card (S)) • (1 : M d d) := by
  ext i j : 2
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases e : i = j
  · subst j
    simp [sign_diag]
  simp only [e, ↓reduceIte, smul_zero]
  let f (s : S) : S := Function.update s i (!s i)
  have hf : Function.Involutive f := by
    intro s
    funext k
    by_cases h : k = i <;> simp [f,h]
  let g (s : S) := outer (signVec s) i j
  have hg (s : S) : g (f s) = -g s := by
    cases hs : s i <;> cases hj : s j <;> simp [hj,g,outer,signVec,vecMulVec,f,hs,Ne.symm e]
  have he := Equiv.sum_comp hf.toPerm g
  change (∑ s, g (f s)) = ∑ s, g s at he
  simp_rw [hg,Finset.sum_neg_distrib] at he
  exact neg_eq_self.mp he

private lemma outer_transform (B : M d d) (x : V) :
    B * outer x * Bᴴ = outer (B *ᵥ x) := by
  rw [outer,outer,mul_vecMulVec,vecMulVec_mul,star_mulVec]

private lemma sign_basis {ρ H : M d d} (hρ : Density ρ) (hH : H.IsHermitian) :
    ∃ (B : M d d) (u : Fin d → ℂ), B * Bᴴ = ρ ∧ Bᴴ * H * B = Matrix.diagonal u := by
  let X := CFC.sqrt ρ
  have hx : X.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hh : (Xᴴ * H * X).IsHermitian := isHermitian_conjTranspose_mul_mul X hH
  let U := hh.eigenvectorUnitary
  have u1 : (U : M d d) * (U : M d d)ᴴ = 1 := U.property.2
  have u2 : (U : M d d)ᴴ * (U : M d d) = 1 := U.property.1
  refine ⟨X * (U : M d d), fun i => hh.eigenvalues i,?_,?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U : M d d),u1,
      one_mul,hx.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hρ.1.nonneg
  · rw [conjTranspose_mul, Matrix.mul_assoc _ Xᴴ, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Xᴴ * H)]
    conv => lhs; rw [spectral_rep hh]
    change (U : M d d)ᴴ * ((U : M d d) * Matrix.diagonal (fun i => (hh.eigenvalues i : ℂ)) * (U : M d d)ᴴ * (U : M d d)) = _
    rw [Matrix.mul_assoc _ (U : M d d)ᴴ,u2,mul_one,← Matrix.mul_assoc,u2,one_mul]

private lemma sign_samples {ρ H : M d d} (hρ : Density ρ) (hH : H.IsHermitian) :
    ∃ x : (S) → V, (∑ s, outer (x s)) = (Fintype.card (S)) • ρ ∧
      ∀ s, (H * outer (x s)).trace = (H * ρ).trace := by
  obtain ⟨B,u,hb,he⟩ := sign_basis hρ hH
  refine ⟨fun s => B *ᵥ signVec s, ?_, fun s => ?_⟩
  · simp_rw [← outer_transform]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_signs, Matrix.mul_smul, mul_one,
      Matrix.smul_mul,hb]
  · rw [← outer_transform,trace_mul_cycle',← Matrix.mul_assoc,← Matrix.mul_assoc,
      he,← hb,trace_mul_cycle',← Matrix.mul_assoc,he]
    simp [Matrix.trace,diag_apply,diagonal_mul,sign_diag]

private def mass (x : V) : ℝ := ∑ i, Complex.normSq (x i)

private lemma mass_nonneg (x : V) : 0 ≤ mass x :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (x i)

private lemma mass_trace (x : V) : (outer x).trace = (mass x : ℂ) := by
  simp [outer,mass,trace,vecMulVec,Complex.mul_conj]

private lemma mass_zero {x : V} (hx : mass x = 0) : outer x = 0 := by
  have he : x = 0 := by
    funext i
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Complex.normSq_nonneg (x j))).mp hx i (Finset.mem_univ _))
  simp [he,outer]

private lemma normalise {H : M d d} {x : V} (hx : 0 < mass x)
    (he : (H * outer x).trace.re = 0) :
    ∃ y : V, mass y = 1/4 ∧ (H * outer y).trace.re = 0 ∧
      (1/4:ℂ) • outer x = (mass x : ℂ) • outer y := by
  let r : ℝ := Real.sqrt (1 / 4 / mass x)
  have hr : (r : ℂ) * (r : ℂ) * (mass x : ℂ) = 1/4 := by
    have h : r*r*mass x = 1/4 := by
      rw [← pow_two,Real.sq_sqrt (by positivity)]
      exact div_mul_cancel₀ _ hx.ne'
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,h]
    norm_num
  have ho : outer ((r:ℂ) • x) = ((r:ℂ) * (r:ℂ)) • outer x := by
    ext i j : 2
    simp [outer,vecMulVec]; ring
  refine ⟨(r:ℂ) • x,?_,?_,?_⟩
  · apply Complex.ofReal_injective
    rw [← mass_trace,ho,trace_smul,smul_eq_mul,mass_trace,hr]
    norm_num
  · rw [ho, Matrix.mul_smul, trace_smul,smul_eq_mul]
    simp [Complex.mul_re,he]
  · rw [ho,smul_smul,mul_comm,hr]

private lemma fixed_masses {ρ H : M d d} (hρ : Density ρ) (hH : H.IsHermitian)
    (h0 : (H * ρ).trace.re = 0) :
    ∃ (w : (S) → ℝ) (y : (S) → V),
      (∀ s, 0 ≤ w s) ∧ (∑ s, w s) = 1 ∧ (∀ s, mass (y s) = 1/4) ∧
      (1/4:ℂ) • ρ = ∑ s, (w s : ℂ) • outer (y s) ∧
      ∀ s, (H * outer (y s)).trace.re = 0 := by
  obtain ⟨x,hs,he⟩ := sign_samples hρ hH
  let n := Fintype.card (S)
  have hn : 0 < (n : ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : ∑ s, mass (x s) = (n : ℝ) := by
    have hy := congrArg trace hs
    rw [trace_sum,trace_smul,hρ.2,nsmul_eq_mul,mul_one] at hy
    simp_rw [mass_trace] at hy
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_natCast]
    exact hy
  obtain ⟨i,hi⟩ : ∃ i, 0 < mass (x i) := by
    by_contra! h
    exact hn.not_ge (hm ▸ Finset.sum_nonpos (fun s _ => h s))
  have hnorm (s : S) :
      ∃ y : V, mass y = 1/4 ∧ (H * outer y).trace.re = 0 ∧
        (1/4:ℂ) • outer (x s) = (mass (x s) : ℂ) • outer y := by
    rcases (mass_nonneg (x s)).eq_or_lt with h|h
    · obtain ⟨y,hy,hj,_⟩ := normalise hi (by rw [he,h0])
      exact ⟨y,hy,hj,by simp [mass_zero h.symm,← h]⟩
    exact normalise h (by rw [he,h0])
  choose y hy hj hk using hnorm
  refine ⟨fun s => mass (x s) / n,y,fun s => div_nonneg (mass_nonneg _) hn.le,
    ?_,hy,?_,hj⟩
  · rw [← Finset.sum_div,hm,div_self hn.ne']
  · have hk' (s : S) :
        ((↑(mass (x s) / n) : ℂ) • outer (y s)) =
          (n : ℂ)⁻¹ • (1/4:ℂ) • outer (x s) := by
      rw [hk,smul_smul,Complex.ofReal_div,Complex.ofReal_natCast,div_eq_mul_inv,mul_comm]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp_rw [hk']
    rw [← Finset.smul_sum,← Finset.smul_sum,hs,← Nat.cast_smul_eq_nsmul ℂ,
      smul_comm (n : ℂ)⁻¹,inv_smul_smul₀ hn']

private lemma fixed_single {ρ P : M d d} (hρ : Density ρ) (hp : IsStarProjection P) :
    ∃ (w : (S) → ℝ) (y : (S) → V),
      (∀ s, 0 ≤ w s) ∧ (∑ s, w s) = 1 ∧ (∀ s, mass (y s) = 1/4) ∧
      (1/4:ℂ) • ρ = ∑ s, (w s : ℂ) • outer (y s) ∧
      ∀ s, (P * ((4:ℂ) • outer (y s))).trace.re = (P * ρ).trace.re := by
  let t := (P * ρ).trace.re
  let H : M d d := P - (t:ℂ) • 1
  have hh : H.IsHermitian := by
    have hP : Pᴴ = P := hp.2
    simp [IsHermitian,H,hP]
  have h0 : (H * ρ).trace.re = 0 := by
    simp [H,sub_mul,trace_smul,hρ.2,t]
  obtain ⟨w,y,hw,ht,hy,hf,hg⟩ := fixed_masses hρ hh h0
  refine ⟨w,y,hw,ht,hy,hf,fun s => ?_⟩
  have hl := hg s
  simp [H,sub_mul,trace_smul,mass_trace,hy,t,Complex.mul_re] at hl
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul]
  norm_num [Complex.mul_re]
  linarith

/-- Refine all four states with a common finite draw, preserving each projected
population in every branch, even those of weight zero. The one-state proof
diagonalises the centred observable in a square-root factorisation of the
state and averages rank-one matrices formed from independent signs. -/
theorem fixed_refinement {ρ : Fin 4 → M d d} (hρ : ∀ i, Density (ρ i))
    {P : M d d} (hp : IsStarProjection P) :
    ∃ (α : Type) (_ : Fintype α) (v : α → ℝ) (A : α → M d 4),
      (∀ x, 0 ≤ v x) ∧ (∑ x, v x) = 1 ∧ (∀ x, WeightedFour (A x)) ∧
      (∀ i, withPrior ρ i = ∑ x, (v x : ℂ) • pureLetters (A x) i) ∧
      ∀ x i, (P * ((4:ℂ) • pureLetters (A x) i)).trace.re = (P * ρ i).trace.re := by
  choose w y spec using fun i => fixed_single (hρ i) hp
  let v (x : Fin 4 → S) := ∏ i, w i (x i)
  let A (x : Fin 4 → S) : M d 4 := of fun a i => y i (x i) a
  have hw (i : Fin 4) := (spec i).2.1
  refine ⟨Fin 4 → S,inferInstance,v,A,fun x => Finset.prod_nonneg fun i _ => (spec i).1 (x i),
    draw_total w hw,fun x i => (spec i).2.2.1 (x i),?_,fun x i => (spec i).2.2.2.2 (x i)⟩
  intro i
  ext a b : 2
  rw [withPrior, (spec i).2.2.2.1, Matrix.sum_apply, Matrix.sum_apply]
  exact (draw_marginal w hw i (fun s => y i s a * star (y i s b))).symm

end
end Birrell.Decode.Att
