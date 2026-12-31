module

public import Birrell.TenResults

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d : ℕ} {E R : M n n} {κ : ℝ}

/-- Eigenvalues indexed with multiplicity. Directions exactly at
the threshold are allowed to be exterior. -/
def lowCount (h : E.IsHermitian) (κ : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => h.eigenvalues i < κ)).card

private theorem low_rank {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Matrix (Fin n) ι ℂ) (A : M n n)
    (h : (Kᴴ * (-A) * K).PosDef)
    (q : ((1-R)ᴴ * A * (1-R)).PosSemidef) : Fintype.card ι ≤ R.rank := by
  have ker {x : ι → ℂ} (hx : (R*K) *ᵥ x = 0) : x = 0 := by
    by_contra nz
    have eq : (1-R) *ᵥ (K *ᵥ x) = K *ᵥ x := by
      rw [Matrix.sub_mulVec,one_mulVec,Matrix.mulVec_mulVec,hx,sub_zero]
    have a : 0 ≤ star ((1-R) *ᵥ (K *ᵥ x)) ⬝ᵥ (A *ᵥ ((1-R) *ᵥ (K *ᵥ x))) := by
      simpa only [star_mulVec, dotProduct_mulVec, vecMul_vecMul,Matrix.mul_assoc] using
        q.dotProduct_mulVec_nonneg (K *ᵥ x)
    rw [eq] at a
    have b : 0 < star (K *ᵥ x) ⬝ᵥ ((-A) *ᵥ (K *ᵥ x)) := by
      simpa only [star_mulVec, dotProduct_mulVec, vecMul_vecMul,Matrix.mul_assoc] using
        h.dotProduct_mulVec_pos nz
    rw [Matrix.neg_mulVec,dotProduct_neg,neg_pos] at b
    exact (not_lt_of_ge a) b
  have inj : Function.Injective (R*K).mulVec := by
    intro x y hxy
    exact sub_eq_zero.mp (ker (by rw [Matrix.mulVec_sub,hxy,sub_self]))
  have full := (PosDef.one (R:=ℂ)).conjTranspose_mul_mul_same inj
  rw [Matrix.mul_one] at full
  rw [← rank_of_isUnit _ full.isUnit,rank_conjTranspose_mul_self]
  exact rank_mul_le_left _ _

/-- A lower bound on the exterior compression alone limits the
dimension of the strict low eigenspace. -/
theorem low_le_rank (h : E.IsHermitian)
    (q : ((1-R)ᴴ * (E - (κ:ℂ) • (1:M n n)) * (1-R)).PosSemidef) :
    lowCount h κ ≤ R.rank := by
  let S := Finset.univ.filter (fun i => h.eigenvalues i < κ)
  let e : S → Fin n := Subtype.val
  let W := (h.eigenvectorUnitary : M n n)
  let K := W.submatrix id e
  let A := E - (κ:ℂ) • (1:M n n)
  have diag : Wᴴ * (-A) * W = Matrix.diagonal (fun i => ((κ-h.eigenvalues i:ℝ):ℂ)) := by
    rw [show -A = (κ:ℂ) • (1:M n n) - E from neg_sub _ _, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, show Wᴴ*W=1 from h.eigenvectorUnitary.property.1,
      show Wᴴ*E*W=_ from spectral_diag h]
    ext i j : 2
    by_cases hj : i=j <;> simp [hj]
  have k : Kᴴ * (-A) * K = (Wᴴ * (-A) * W).submatrix e e := by
    change (W.submatrix id e)ᴴ * (-A).submatrix id id * W.submatrix id e = _
    rw [conjTranspose_submatrix,← submatrix_mul _ _ e id id Function.bijective_id,
      ← submatrix_mul _ _ e id e Function.bijective_id]
  change S.card ≤ _
  rw [← Fintype.card_coe]
  refine low_rank K A ?_ q
  rw [k,diag,submatrix_diagonal _ e Subtype.val_injective]
  exact PosDef.diagonal fun i => Complex.zero_lt_real.mpr
    (sub_pos.mpr (Finset.mem_filter.mp i.property).2)

theorem count_of_sensitivity (h : E.IsHermitian) (r : IsStarProjection R)
    (q : (E - (κ:ℂ) • (1-R)).PosSemidef) : lowCount h κ ≤ R.rank := by
  have m := q.conjTranspose_mul_mul_same (1-R)
  apply low_le_rank h
  rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  rwa [Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul,
    show (1-R)*(1-R)=1-R from r.one_sub.isIdempotentElem] at m

/-- Enlarge the strict low eigenspace by choosing any needed extra
eigenvectors. The complete low space is retained at threshold ties. -/
theorem projector_of_count (hd : d ≤ n) (he : E.PosSemidef)
    (h : lowCount he.isHermitian κ ≤ d) :
    ∃ R : M n n, IsStarProjection R ∧ R.rank=d ∧ (E - (κ:ℂ) • (1-R)).PosSemidef := by
  let V := he.isHermitian.eigenvectorUnitary
  let v := he.isHermitian.eigenvalues
  let S := Finset.univ.filter (fun i => v i < κ)
  obtain ⟨F,hF,_,k⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) h
    (by simpa using hd)
  let z := fun i => (if i ∈ F then (1:ℝ) else 0)
  let P := spectralMat V z
  have r : IsStarProjection P := by
    refine ⟨?_,spectral_herm V z⟩
    change P * P = P
    unfold P
    rw [spectral_mul]
    apply congrArg (spectralMat V)
    funext i
    by_cases t : i ∈ F <;> simp [t,z]
  refine ⟨P,r,?_,?_⟩
  · have tr := projection_rank_trace r
    rw [show P=spectralMat V z from rfl, spectral_trace, Complex.ofReal_re] at tr
    have t : ∑ i, z i = d := by simp [z,k]
    exact_mod_cast tr.symm.trans t
  · let D := Matrix.diagonal (fun i => (v i : ℂ))
    let L := Matrix.diagonal (fun i => (z i : ℂ))
    have ge (i) : 0 ≤ v i - κ * (1-z i) := by
      by_cases p : i ∈ F
      · simpa [z,p,v] using he.eigenvalues_nonneg i
      have t : κ ≤ v i := le_of_not_gt fun f =>
        p (hF (Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩))
      simp [z,p,t]
    have diag : (D - (κ:ℂ) • ((1:M n n)-L)).PosSemidef := by
      have e : D - (κ:ℂ) • ((1:M n n)-L) =
          Matrix.diagonal (fun i => ((v i - κ*(1-z i):ℝ):ℂ)) := by
        ext i j : 2
        by_cases h : i=j <;> simp [D,L,h]
      rw [e]
      exact posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (ge i)
    have t := diag.mul_mul_conjTranspose_same (V:M n n)
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul,Matrix.smul_mul,Matrix.sub_mul,
      show (V:M n n) * (V:M n n)ᴴ=1 from V.property.2] at t
    rw [show E = (V:M n n)*D*(V:M n n)ᴴ from spectral_rep he.isHermitian]
    exact t

/-- Paper 2, Appendix F. Characterize existence of a rank-d
projector by a count including multiplicity, even for zero eigenvalues. -/
theorem spectral_criterion (hd : d ≤ n) (he : E.PosSemidef) :
    (∃ R : M n n, IsStarProjection R ∧ R.rank=d ∧ (E - (κ:ℂ) • (1-R)).PosSemidef) ↔
    lowCount he.isHermitian κ ≤ d := by
  refine ⟨?_,projector_of_count hd he⟩
  rintro ⟨R,r,k,p⟩
  exact (count_of_sensitivity he.isHermitian r p).trans_eq k

end
end Birrell.Cal
