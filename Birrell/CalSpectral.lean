module

public import Birrell.CalSpecLow

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d : ℕ} {E R : M n n} {κ : ℝ}

private theorem trace_psd {F : M n n} {a : ℝ} (hf : F.PosSemidef) (b : F.trace.re ≤ a) :
    ((a:ℂ) • (1:M n n) - F).PosSemidef := by
  let V := hf.isHermitian.eigenvectorUnitary
  let v := hf.isHermitian.eigenvalues
  let D := Matrix.diagonal (fun i => (v i:ℂ))
  have eq : F = spectralMat V v := spectral_rep hf.isHermitian
  have s : ∑ i, v i ≤ a := by rwa [eq,spectral_trace,Complex.ofReal_re] at b
  have u (i) : v i ≤ a :=
    (Finset.single_le_sum (f:=v) (fun j _ => hf.eigenvalues_nonneg j)
      (Finset.mem_univ i)).trans s
  have e : (a:ℂ) • (1:M n n) - D = Matrix.diagonal (fun i => ((a-v i:ℝ):ℂ)) := by
    ext i j : 2
    by_cases h : i=j <;> simp [D,h]
  have p : ((a:ℂ) • (1:M n n) - D).PosSemidef := by
    rw [e]
    exact posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (sub_nonneg.mpr (u i))
  have t := p.mul_mul_conjTranspose_same (V:M n n)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul,Matrix.smul_mul,
    show (V:M n n) * (V:M n n)ᴴ=1 from V.property.2] at t
  rw [eq]
  exact t

variable {k : ℕ} {T : M n k}

/-- The basis vectors are the orthonormal columns of T. The certificate
gives a lower bound for compression to their full span. -/
theorem exterior_bound (hc : (1-E).PosSemidef) (unit : Tᴴ*T=1)
    (sum : (∑ i, (1-((Tᴴ*E*T) i i).re)) ≤ 1-κ) :
    (Tᴴ*(E - (κ:ℂ) • (1:M n n))*T).PosSemidef := by
  have p := hc.conjTranspose_mul_mul_same T
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,unit] at p
  have b : (1 - Tᴴ*E*T).trace.re ≤ 1-κ := by
    simpa [Matrix.trace,Complex.re_sum] using sum
  have a := trace_psd p b
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,unit]
  rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul] at a
  convert a using 1
  abel

theorem basis_count (dim : n = d+k) (h : E.IsHermitian) (hc : (1-E).PosSemidef)
    (unit : Tᴴ*T=1) (sum : (∑ i, (1-((Tᴴ*E*T) i i).re)) ≤ 1-κ) :
    lowCount h κ ≤ d := by
  let Q := T*Tᴴ
  have a : IsStarProjection Q := by
    refine ⟨?_, isHermitian_mul_conjTranspose_self T⟩
    change Q*Q=Q
    unfold Q
    rw [← Matrix.mul_assoc,Matrix.mul_assoc T,unit,Matrix.mul_one]
  have tr : Q.trace.re = (k:ℝ) := by
    rw [show Q=T*Tᴴ from rfl,trace_mul_comm,unit,trace_one,Complex.natCast_re,Fintype.card_fin]
  have rank : (1-Q).rank = d := by
    have r := projection_rank_trace a.one_sub
    rw [trace_sub,Complex.sub_re,trace_one,Complex.natCast_re,Fintype.card_fin,tr] at r
    have b : (n:ℝ)=d+(k:ℝ) := by exact_mod_cast dim
    exact_mod_cast (show ((1-Q).rank:ℝ)=d by linarith)
  refine le_trans (low_le_rank h ?_) rank.le
  rw [sub_sub_cancel]
  have q := (exterior_bound hc unit sum).mul_mul_conjTranspose_same T
  simpa only [Q,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using q

/-- Appendix F, sufficient test from a complete orthonormal exterior
basis. The witness projector may differ from the intended one. -/
theorem basis_sufficient (dim : n = d+k) (he : E.PosSemidef) (hc : (1-E).PosSemidef)
    (unit : Tᴴ*T=1) (sum : (∑ i, (1-((Tᴴ*E*T) i i).re)) ≤ 1-κ) :
    ∃ R : M n n, IsStarProjection R ∧ R.rank=d ∧ (E - (κ:ℂ) • (1-R)).PosSemidef :=
  projector_of_count (by omega) he (basis_count dim he.isHermitian hc unit sum)

theorem five_sufficient (dim : n = d+5) (he : E.PosSemidef) (hc : (1-E).PosSemidef)
    {U : M n 5} (unit : Uᴴ*U=1) (each : ∀ i, 0.96 ≤ ((Uᴴ*E*U) i i).re) :
    ∃ R : M n n, IsStarProjection R ∧ R.rank=d ∧ (E - (0.8:ℂ) • (1-R)).PosSemidef := by
  rw [show (0.8:ℂ) = ((0.8:ℝ):ℂ) by norm_num]
  apply basis_sufficient dim he hc unit
  have comp : (∑ i, (1-((Uᴴ*E*U) i i).re)) ≤ ∑ _ : Fin 5, (0.04:ℝ) :=
    Finset.sum_le_sum (fun i _ => by linarith only [each i])
  exact comp.trans (by norm_num)

/-- At any strictly positive threshold up to one the strict low
eigenspace of a projection is exactly the zero eigenspace. -/
theorem projector_low (h : E.IsHermitian) (p : IsStarProjection E)
    (lo : 0 < κ) (hi : κ ≤ 1) : lowCount h κ = n-E.rank := by
  let V := (h.eigenvectorUnitary : M n n)
  let D := Matrix.diagonal fun i => (h.eigenvalues i:ℂ)
  have u : V * Vᴴ = 1 := h.eigenvectorUnitary.property.2
  have hd : Vᴴ*E*V = D := spectral_diag h
  have sq : D*D=D := by
    rw [← hd]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ, u,Matrix.one_mul,← Matrix.mul_assoc E E,
      show E * E = E from p.isIdempotentElem]
  unfold D at sq
  rw [diagonal_mul_diagonal] at sq
  have cut (i) : h.eigenvalues i < κ ↔ h.eigenvalues i = 0 := by
    have y := congrArg (fun B : M n n => B i i) sq
    simp only [diagonal_apply_eq,← Complex.ofReal_mul,Complex.ofReal_inj] at y
    have t : h.eigenvalues i * (h.eigenvalues i - 1) = 0 := by
      rw [mul_sub,y,mul_one,sub_self]
    rcases (mul_eq_zero.mp t).imp_right sub_eq_zero.mp with r|r
    · simp [r,lo]
    · simp [r,not_lt.mpr hi]
  have card := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
    (fun i => h.eigenvalues i = 0)
  rw [Finset.card_univ,Fintype.card_fin] at card
  unfold lowCount
  rw [h.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  simp_rw [cut]
  exact Nat.eq_sub_of_add_eq card

end
end Birrell.Cal
