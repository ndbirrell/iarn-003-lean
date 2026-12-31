module

public import Birrell.SixCommon

@[expose] public section
set_option autoImplicit false
namespace Birrell.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {D d : ℕ} {π : Fin D → ℝ} {G : Game d}

def low (π : Fin D → ℝ) (hD : 2 ≤ D) := π ⟨0,by omega⟩
def nextPr (π : Fin D → ℝ) (hD : 2 ≤ D) := π ⟨1,by omega⟩

theorem first_pair (hp : Prior π) (hD : 2 ≤ D) :
    0 < low π hD ∧ 0 < nextPr π hD ∧ low π hD ≤ nextPr π hD :=
  ⟨hp.1 _,hp.1 _,hp.2.1 (show (⟨0,by omega⟩ : Fin D) ≤ ⟨1,by omega⟩ by
    apply Fin.le_def.mpr; simp)⟩

theorem missed_one (π : Fin D → ℝ) (hD : 2 ≤ D) {t : Fin (D+1)} (ht : t.val = 1) :
    missed π t = low π hD := by
  have e : Finset.univ.filter (fun j : Fin D => j.val < t.val) = {⟨0,by omega⟩} := by
    ext j; simp [Fin.ext_iff,ht]
  rw [missed,← Finset.sum_filter,e,Finset.sum_singleton]
  rfl

theorem missed_two (π : Fin D → ℝ) (hD : 2 ≤ D) {t : Fin (D+1)} (ht : t.val = 2) :
    missed π t = low π hD + nextPr π hD := by
  have e : Finset.univ.filter (fun j : Fin D => j.val < t.val) =
      {⟨0,by omega⟩,⟨1,by omega⟩} := by
    ext j; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton,Fin.ext_iff]; omega
  rw [missed,← Finset.sum_filter,e,Finset.sum_pair (by simp [Fin.ext_iff])]
  rfl

theorem missed_many (hp : Prior π) (hD : 2 ≤ D) {t : Fin (D+1)} (ht : 2 ≤ t.val) :
    low π hD + nextPr π hD ≤ missed π t := by
  rw [← missed_two π hD (t := ⟨2,by omega⟩) rfl,missed,missed]
  apply Finset.sum_le_sum
  intro i _
  change (if i.val < 2 then π i else 0) ≤ _
  split_ifs <;> first | exact le_rfl | exact (hp.1 i).le | omega

theorem pair_le_one (hp : Prior π) (hD : 2 ≤ D) :
    low π hD + nextPr π hD ≤ 1 := by
  rw [← missed_two π hD (t := ⟨2,by omega⟩) rfl]
  calc
    _ ≤ ∑ i, π i := Finset.sum_le_sum fun i _ => by
      split <;> first | exact le_rfl | exact (hp.1 i).le
    _ = _ := hp.2.2

theorem pass_two (dim : d = D+2) (hp : Prior π) {m p : ℝ}
    (h : (m,p) ∈ rankPairs G 2) : (m,0,p) ∈ observed G π := by
  have e : d-D=2 := by omega
  have z : (m,p) ∈ rankPairs G (d-D+(0 : Fin (D+1)).val) := by simpa [e] using h
  simpa [tag,missed_zero] using tag_mem (by omega) hp 0 z

theorem pass_three (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D) {m p : ℝ}
    (h : (m,p) ∈ rankPairs G 3) : (m,low π hD,p) ∈ observed G π := by
  let t : Fin (D+1) := ⟨1,by omega⟩
  have z : (m,p) ∈ rankPairs G (d-D+t.val) := by
    rwa [show d-D+t.val=3 by dsimp [t]; omega]
  have u := tag_mem (by omega) hp t z
  rwa [tag,missed_one π hD (t := t) rfl] at u

theorem pass_four (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D) (γ : ℝ) :
    (0,low π hD+nextPr π hD,1) ∈ observed (game d γ) π := by
  let t : Fin (D+1) := ⟨2,by omega⟩
  have z : ((0:ℝ),1) ∈ rankPairs (game d γ) (d-D+t.val) := by
    rw [show d-D+t.val=4 by dsimp [t]; omega]
    exact subset_convexHull ℝ _ (four_point γ (by omega))
  have u := tag_mem (by omega) hp t z
  rwa [tag,missed_two π hD (t := t) rfl] at u

end
end Birrell.Six
