module

public import Birrell.Compression

/-! Appendix B6. Round the middle eigenvalue along the direction of K.
Selecting a branch of at least the average penalised score is enough.
No eigenbasis or independent random variables are needed. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell
open Matrix
noncomputable section

def Full (H : M 3 3) : Prop :=
  H.IsHermitian ∧ H*H = 1 ∧ (H.trace = 1 ∨ H.trace = -1)

def MiddleZero (H : M 3 3) : Prop :=
  H.IsHermitian ∧ H.trace = 0 ∧ sqF H = 2

def Vertex (H : M 3 3) (k : ℕ) : Prop :=
  (k = 0 ∧ Full H) ∨ (k = 1 ∧ MiddleZero H)

private theorem raw (R : Readout) (j : Fin 3) :
    let F := R.F j
    let K := R.K j
    let g : ℂ := R.g j
    F*F + K*Kᴴ = 1 ∧ F*K = (-g) • K ∧ Kᴴ*K = (1-g^2) • (1 : M 1 1) := by
  have hu := R.refl j
  unfold reflectionBlock at hu
  rw [fromBlocks_multiply] at hu
  have he := fromBlocks_inj.mp (hu.trans fromBlocks_one.symm)
  refine ⟨he.1, ?_, ?_⟩
  · simpa [Matrix.mul_smul, neg_smul] using eq_neg_of_add_eq_zero_left he.2.1
  · have d := he.2.2.2
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← pow_two] at d
    rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq d

private def mid (R : Readout) (j : Fin 3) : M 3 3 :=
  (1 - (R.g j : ℂ)^2)⁻¹ • (R.K j * (R.K j)ᴴ)

private theorem mid_spec (R : Readout) (j : Fin 3) (h : (R.g j)^2 < 1) :
    let P := mid R j
    let g : ℂ := R.g j
    P.IsHermitian ∧ P.trace = 1 ∧ P*P = P ∧ R.F j*P = (-g) • P ∧
    P*R.F j = (-g) • P ∧ R.F j*R.F j = 1 - (1-g^2) • P := by
  obtain ⟨ff,fk,kk⟩ := raw R j
  have nz : (1 - (R.g j : ℂ)^2) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr h).ne'
  have herm : (mid R j).IsHermitian := by
    show (mid R j)ᴴ = _
    simp [mid]
  have fp : R.F j * mid R j = (-(R.g j : ℂ)) • mid R j := by
    rw [mid, Matrix.mul_smul, ← Matrix.mul_assoc, fk, Matrix.smul_mul, smul_comm]
  refine ⟨herm, ?_, ?_, fp, ?_, ?_⟩
  · rw [mid, trace_smul, trace_mul_comm, kk, trace_smul, trace_one]
    simp [nz]
  · unfold mid
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (R.K j)ᴴ,
      kk, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, inv_smul_smul₀ nz]
  · simpa [conjTranspose_smul, herm.eq, (R.herm j).eq] using congrArg Matrix.conjTranspose fp
  · rw [mid, smul_inv_smul₀ nz]
    exact eq_sub_of_add_eq ff

private def replaceMid (R : Readout) (j : Fin 3) (s : ℝ) : M 3 3 :=
  R.F j + ((R.g j : ℂ) + (s : ℂ)) • mid R j

private theorem replace_spec (R : Readout) (j : Fin 3) (h : (R.g j)^2 < 1) (s : ℝ) :
    let H := replaceMid R j s
    H.IsHermitian ∧ H.trace = (s : ℂ) ∧
      H*H = 1 + ((s : ℂ)^2-1) • mid R j := by
  obtain ⟨herm,tr,pp,fp,pf,ff⟩ := mid_spec R j h
  dsimp only [replaceMid]
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.IsHermitian.add (R.herm j)
    show _ᴴ = _
    simp [herm.eq]
  · rw [trace_add, trace_smul, tr, reflection_trace (R.balance j), smul_eq_mul]
    ring
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, pp,fp,pf,ff]
    module

private theorem endpoint (R : Readout) (j : Fin 3) (h : (R.g j)^2 < 1)
    (s : ℝ) (hs : s = 1 ∨ s = -1) : Full (replaceMid R j s) := by
  obtain ⟨herm,tr,sq⟩ := replace_spec R j h s
  refine ⟨herm, ?_, ?_⟩
  · rw [sq]; rcases hs with rfl|rfl <;> norm_num
  · rw [tr]; rcases hs with rfl|rfl <;> norm_num

private theorem midpoint (R : Readout) (j : Fin 3) (h : (R.g j)^2 < 1) :
    MiddleZero (replaceMid R j 0) := by
  obtain ⟨herm,tr,sq⟩ := replace_spec R j h 0
  refine ⟨herm, by simpa using tr, ?_⟩
  rw [sqF, hs, herm.eq, sq, trace_add, trace_one, trace_smul, (mid_spec R j h).2.1]
  norm_num

private theorem already (R : Readout) (j : Fin 3) (h : (R.g j)^2 = 1) :
    Full (R.F j) := by
  obtain ⟨ff,_,_⟩ := raw R j
  have hk := (block_norms (R.herm j) (R.balance j) (R.refl j)).1
  rw [h, sub_self, sqF_entries] at hk
  have z : R.K j = 0 := by
    ext a c : 2
    apply Complex.normSq_eq_zero.mp
    have hz := Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (s := Finset.univ)
        fun u _ => Complex.normSq_nonneg (R.K j u i)) |>.mp hk
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => Complex.normSq_nonneg (R.K j u c))).mp
      (hz c (Finset.mem_univ c)) a (Finset.mem_univ a)
  refine ⟨R.herm j, by simpa [z] using ff, ?_⟩
  rw [reflection_trace (R.balance j)]
  have s : R.g j = 1 ∨ R.g j = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    simpa using h
  rcases s with h₁|h₁ <;> simp [h₁]


private theorem eval_mid (R : Readout) (j : Fin 3) (N : M 3 3) (s : ℝ) :
    evalBlock (replaceMid R j s) N =
    evalBlock (R.F j) N + (R.g j + s)*evalBlock (mid R j) N := by
  simp [replaceMid, evalBlock, Matrix.add_mul, trace_smul, Complex.mul_re]

/-- For each question choose the better endpoint after crediting a zero
middle eigenvalue by 1/15 in bias units. This derandomises the rounding. -/
theorem round_one (R : Readout) (j : Fin 3) (N : M 3 3) :
    ∃ (H : M 3 3) (k : ℕ), Vertex H k ∧
    evalBlock (R.F j) N + sqF (R.K j)/30 ≤ evalBlock H N + (k:ℝ)/15 := by
  rw [(block_norms (R.herm j) (R.balance j) (R.refl j)).1]
  rcases (g_bound R j).eq_or_lt with eq|lt
  · exact ⟨R.F j, 0, Or.inl ⟨rfl, already R j eq⟩, by simp [eq]⟩
  let r := |R.g j|
  have hr : 0 ≤ r := abs_nonneg _
  have hr2 : r^2 = (R.g j)^2 := sq_abs _
  have hr1 : r ≤ 1 := by nlinarith only [lt,hr2]
  obtain ⟨s,hs,hsg⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ r*s = -R.g j := by
    rcases le_total 0 (R.g j) with pos|neg
    · exact ⟨-1, Or.inr rfl, by simp [r, abs_of_nonneg pos]⟩
    · exact ⟨1, Or.inl rfl, by simp [r, abs_of_nonpos neg]⟩
  have mean : evalBlock (R.F j) N + (1-(R.g j)^2)/30 ≤
      r * evalBlock (replaceMid R j s) N +
      (1-r) * (evalBlock (replaceMid R j 0) N + 1/15) := by
    rw [eval_mid, eval_mid]
    linarith only [hr2, sq_nonneg (1-r), congrArg (fun a => a * evalBlock (mid R j) N) hsg]
  by_cases comp : evalBlock (replaceMid R j s) N ≤ evalBlock (replaceMid R j 0) N + 1/15
  · refine ⟨replaceMid R j 0, 1, Or.inr ⟨rfl, midpoint R j lt⟩, ?_⟩
    rw [Nat.cast_one]
    linarith only [mean, mul_le_mul_of_nonneg_left comp hr]
  · refine ⟨replaceMid R j s, 0, Or.inl ⟨rfl, endpoint R j lt s hs⟩, ?_⟩
    rw [Nat.cast_zero]
    linarith only [mean, mul_le_mul_of_nonneg_left (le_of_not_ge comp) (sub_nonneg.mpr hr1)]

theorem round_three (R : Readout) (V : M 3 4) :
    ∃ (H : Fin 3 → M 3 3) (k : Fin 3 → ℕ), (∀ j, Vertex (H j) (k j)) ∧
    projectedScore V R.F + defect R/180 ≤ projectedScore V H + (↑(∑ j, k j) : ℝ)/90 := by
  choose H k hk using fun j => round_one R j (walsh (colOuter V V) j)
  refine ⟨H,k,fun j => (hk j).1,?_⟩
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hk j).2)
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, evalBlock] at tot
  unfold projectedScore defect
  rw [Nat.cast_sum]
  linarith only [tot]

theorem vertex_norm {H : M 3 3} {k : ℕ} (h : Vertex H k) :
    H.IsHermitian ∧ sqF (center H) = 8/3 - 2/3*(k : ℝ) := by
  rcases h with ⟨rfl,hH,h2,ht⟩ | ⟨rfl,hH,ht,hn⟩
  · refine ⟨hH, ?_⟩
    unfold sqF hs center
    rw [conjTranspose_sub, hH.eq, conjTranspose_smul, conjTranspose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one]
    rcases ht with ht|ht <;>
      norm_num [h2, trace_sub, trace_smul, trace_one, ht, Complex.mul_re, Complex.mul_im]
  · exact ⟨hH, by norm_num [center, ht, hn]⟩
