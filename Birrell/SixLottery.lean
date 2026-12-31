module

public import Birrell.SixPrior
public import Birrell.SixPerfect

@[expose] public section
set_option autoImplicit false
namespace Birrell.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d D n : ℕ} {γ M V : ℝ} {π : Fin D → ℝ}

/-- A saturated ceiling leaves no slack on any component of positive weight. -/
theorem saturation {w x : Fin n → ℝ} (hw : w ∈ weights n) {b : ℝ}
    (h : ∀ i, x i ≤ b) (hs : b ≤ ∑ i, w i * x i) (i : Fin n) (hi : 0 < w i) :
    x i = b := by
  have nn (j : Fin n) (_ : j ∈ Finset.univ) : 0 ≤ w j * (b-x j) :=
    mul_nonneg (hw.1 j) (sub_nonneg.mpr (h j))
  have e : (∑ j, w j * (b-x j)) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg nn)
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw.2,one_mul]
    exact sub_nonpos.mpr hs
  have z := (Finset.sum_eq_zero_iff_of_nonneg nn).mp e i (Finset.mem_univ _)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hi.ne')).symm

theorem lottery_line {x y w : Fin n → ℝ} (hw : w ∈ weights n) {a b X : ℝ}
    (hb : 0 ≤ b) (hx : (∑ i, w i*x i) ≤ X)
    (hy : ∀ i, 0 < w i → y i ≤ a+b*x i) :
    (∑ i, w i*y i) ≤ a+b*X := by
  have step (i : Fin n) : w i*y i ≤ w i*a+b*(w i*x i) := by
    rcases (hw.1 i).eq_or_lt with z|p
    · simp [← z]
    · rw [mul_left_comm b,← mul_add]
      exact mul_le_mul_of_nonneg_left (hy i p) p.le
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => step i
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hw.2,one_mul] at total
  exact total.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx hb))

/-- Supporting lines of the perfect-play cost region. -/
theorem cost_line {x y w : Fin n → ℝ} (hw : w ∈ weights n) {a b : ℝ}
    (hb : 0 ≤ b) (hx : (∑ i, w i*x i) ≤ M) (hy : (∑ i, w i*y i) ≤ V)
    (h : ∀ i, 0 < w i → a-b*x i ≤ y i) : a-b*M ≤ V := by
  have t := lottery_line (y := fun i => -y i) hw (a := -a) hb hx
    (fun i hi => by linarith only [h i hi])
  simp only [mul_neg,Finset.sum_neg_distrib] at t
  linarith only [t,hy]

theorem perfect_rank {k : ℕ} {z : ℝ × ℝ} (hg : 0 ≤ γ)
    (hz : z ∈ rankPairs (game d γ) k) (he : z.2 = 1) : 1-(k:ℝ)/4 ≤ z.1 :=
  (face (fun _ hy => ⟨rank_le_one hg (subset_convexHull ℝ _ hy),perfect_cost hg hy⟩)
    hz).2 he

theorem perfect_lines (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D)
    (hg : 0 ≤ γ) {t : Fin (D+1)} {z : ℝ × ℝ}
    (hz : z ∈ rankPairs (game d γ) (d-D+t.val)) (he : z.2 = 1) :
    2*low π hD - (4*low π hD)*z.1 ≤ missed π t ∧
    low π hD+nextPr π hD - (4*nextPr π hD)*z.1 ≤ missed π t := by
  obtain ⟨p,q,r⟩ := first_pair hp hD
  have cost := perfect_rank hg hz he
  rw [show d-D=2 by omega] at cost
  by_cases a : t.val=0
  · rw [show t = 0 from Fin.ext a,missed_zero]
    rw [a] at cost
    norm_num at cost
    constructor <;> nlinarith
  by_cases b : t.val=1
  · rw [missed_one π hD b]
    rw [b] at cost
    norm_num at cost
    constructor <;> nlinarith
  have l := missed_many hp hD (t := t) (by omega)
  have c := (rank_cost hz).1
  constructor <;> linarith only [r,l,mul_nonneg p.le c,mul_nonneg q.le c]

end
end Birrell.Six
