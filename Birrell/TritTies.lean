module

public import Birrell.TritPlay
public import Birrell.TritSpace

/-! In one question column, the tie changes are the unsigned edges
of the complete bipartite graph on the two sign classes. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Trit
open Module Decode
noncomputable section

abbrev Column := Fin 4 → ℝ

def basisCol (i : Fin 4) : Column := fun k => if k = i then 1 else 0

def bipolar (j : Fin 3) : Column →ₗ[ℝ] ℝ where
  toFun x := ∑ i, signD j i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_left_comm]

theorem bipolar_basis (j : Fin 3) (i : Fin 4) : bipolar j (basisCol i) = signD j i := by
  simp [bipolar, basisCol, mul_ite]

def crossings (j : Fin 3) : Set Column :=
  {x | ∃ i l, signD j i ≠ signD j l ∧ x = basisCol i + basisCol l}

private theorem edge_in_span (j : Fin 3) (i l : Fin 4) (h : signD j i ≠ signD j l) :
    basisCol i + basisCol l ∈ Submodule.span ℝ (crossings j) :=
  Submodule.subset_span ⟨i, l, h, rfl⟩

/-- Compare each input to input zero. For a positive sign, subtract
two edges with a common negative endpoint. -/
theorem centered_mem (j : Fin 3) (i : Fin 4) :
    basisCol i - signD j i • basisCol 0 ∈ Submodule.span ℝ (crossings j) := by
  rcases sign_value j i with h | h
  · obtain ⟨l, hl⟩ : ∃ l, signD j l = -1 := by
      fin_cases j
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
    have hi := edge_in_span j i l (by rw [h, hl]; norm_num)
    have hz := edge_in_span j 0 l (by rw [sign_zero, hl]; norm_num)
    rw [h, one_smul]
    simpa only [add_sub_add_right_eq_sub] using
      (Submodule.span ℝ (crossings j)).sub_mem hi hz
  · have hi := edge_in_span j i 0 (by rw [h, sign_zero]; norm_num)
    simpa [h] using hi

/-- The edge span is exactly the subspace of changes leaving this score fixed. -/
theorem crossings_span (j : Fin 3) :
    Submodule.span ℝ (crossings j) = LinearMap.ker (bipolar j) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, l, hil, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, bipolar_basis, bipolar_basis]
    rcases sign_value j i with hi | hi <;> rcases sign_value j l with hl | hl <;>
      norm_num [hi, hl] at hil <;> norm_num [hi, hl]
  · intro x hx
    have hx' : ∑ i, x i * signD j i = 0 := by
      change ∑ i, signD j i * x i = 0 at hx
      simpa only [mul_comm] using hx
    have repr : ∑ i, x i • basisCol i = x := by
      funext k
      simp [basisCol, Finset.sum_apply, mul_ite]
    have eq : ∑ i, x i • (basisCol i - signD j i • basisCol 0) = x := by
      simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, repr, ← Finset.sum_smul,
        hx', zero_smul, sub_zero]
    rw [← eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (centered_mem j i)

theorem crossings_dimension (j : Fin 3) :
    finrank ℝ (Submodule.span ℝ (crossings j)) = 3 := by
  rw [crossings_span]
  have h : bipolar j ≠ 0 := by
    intro e
    have := bipolar_basis j 0
    rw [e, sign_zero] at this
    exact zero_ne_one this
  have d := Dual.finrank_ker_add_one_of_ne_zero h
  rw [finrank_pi, Fintype.card_fin] at d
  omega

/-- Place a vector in one column of an otherwise zero table. -/
def insertCol (j : Fin 3) : Column →ₗ[ℝ] Table where
  toFun x i m := if m = j then x i else 0
  map_add' x y := by funext i m; by_cases h : m = j <;> simp [h]
  map_smul' r x := by funext i m; by_cases h : m = j <;> simp [h]

theorem insertCol_basis (i : Fin 4) (j : Fin 3) :
    insertCol j (basisCol i) = unitEntry i j := by
  funext k m
  by_cases h : m = j <;> simp [insertCol, basisCol, unitEntry, h]

theorem column_mem (j : Fin 3) (x : Column) (hx : bipolar j x = 0) :
    insertCol j x ∈ vectorSpan ℝ face := by
  have sub : Submodule.span ℝ (crossings j) ≤ (vectorSpan ℝ face).comap (insertCol j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, l, hil, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_add, insertCol_basis, insertCol_basis]
    exact edge_mem i l j hil
  rw [crossings_span] at sub
  exact sub (LinearMap.mem_ker.mpr hx)

/-- Every simultaneous change preserving the three column scores is
a sum of changes supported on individual columns. -/
theorem scores_ker_le : LinearMap.ker scores ≤ vectorSpan ℝ face := by
  intro P h
  have eq : ∑ j, insertCol j (fun i => P i j) = P := by
    funext k m
    simp [insertCol, Finset.sum_apply]
  rw [← eq]
  apply Submodule.sum_mem
  intro j _
  apply column_mem
  exact congrFun (LinearMap.mem_ker.mp h) j

end
end Birrell.Trit
