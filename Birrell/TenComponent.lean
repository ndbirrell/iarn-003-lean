module

public import Birrell.TenPrices
public import Birrell.TenCompress
public import Birrell.TenErrors

@[expose] public section
set_option autoImplicit false
namespace Birrell.Ten
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp εg εp : ℝ}

variable {m v T g p : ℝ}

private theorem sum_layer {ι : Type} [Fintype ι] {w x y : ι → ℝ}
    (nb : 0 ≤ b) (nc : 0 ≤ c) (nn : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1)
    (ix : ∑ i, w i * x i ≤ m) (iy : ∑ i, w i * y i ≤ v)
    (h : ∀ i, T ≤ a+c*y i+b*x i) : T ≤ a+b*m+c*v := by
  calc
    T = ∑ i, w i*T := by rw [← Finset.sum_mul,one,one_mul]
    _ ≤ ∑ i, (w i*a+b*(w i*x i)+c*(w i*y i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (mul_le_mul_of_nonneg_left (h i) (nn i)).trans_eq (by ring)
    _ = a+b*(∑ i, w i*x i)+c*(∑ i, w i*y i) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,one,
        one_mul,Finset.mul_sum,Finset.mul_sum]
    _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ix nb))
      (mul_le_mul_of_nonneg_left iy nc)

/-- The affine test after compression, before any inflation. The
receiver still uses the original physical preparations and readouts. -/
theorem compressed_score (dim : d = D+2) (hg : 0 ≤ γ) (ha : a < 1)
    (h : Regime d D a b c) (line : PlaneLine n γ a b)
    {ρ L : Fin 4 → M n n} {E F : Fin 3 → M n n} {R S : M n n} {H σ : Fin D → M n n}
    (state : ∀ i, Density (ρ i)) (bits : ∀ j, BinaryEffects (E j) (F j))
    (sim : Simulated L) (det : Detector S H σ) (r : IsStarProjection R) (k : R.rank=d) :
    paperSuccess ρ E F - γ*matchLoss ρ L ≤
      a+b*paperCost (R*S*R) ρ+c*auxError (uniform D) (fun j => R*H j*R) σ := by
  have hd := h.size
  have hn := R.rank_le_card_width
  rw [k,Fintype.card_fin] at hn
  obtain ⟨w,P,nn,one,f,ix,iy⟩ :=
    compressed_layers dim (uniform_prior (by omega)) r k det (avg_density state)
  unfold Lat.avg at ix
  simp_rw [cost_of_mean] at ix
  obtain ⟨nb,nc⟩ := h.nonneg ha
  exact sum_layer (x:=fun t => paperCost (P t) ρ) (y:=fun t => missed (uniform D) t)
    nb nc nn one ix iy fun t => layer_score dim hn hg ha h line t state bits sim (f t).1 (f t).2

/-- The exterior populations in this inequality are the component's
actual values. Only their expectations will be capped. -/
theorem pointwise (dim : d = D+2) (hg : 0 ≤ γ) (ha : a < 1)
    (h : Regime d D a b c) (line : PlaneLine n γ a b) (eg : 0 < ηg) (ep : 0 < ηp)
    (trial : Trial n d D γ m v T g p) :
    T ≤ A a b c ηg ηp g p + B b ηg*m + C c ηp*v := by
  obtain ⟨ρ,E,F,L,S,H,σ,R,state,bits,sim,det,r,k,rfl,rfl,rfl,rfl,rfl⟩ := trial
  have hd := h.size
  obtain ⟨nb,nc⟩ := h.nonneg ha
  have z := compressed_score dim hg ha h line state bits sim det r k
  have x := game_inflate r state det eg
  have y := aux_inflate (uniform_prior (by omega)) r det ep
  unfold A B C
  linarith only [z,mul_le_mul_of_nonneg_left x nb,mul_le_mul_of_nonneg_left y nc]

end
end Birrell.Ten
