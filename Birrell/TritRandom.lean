module

public import Birrell.TritBase
public import Birrell.MonitorHull

/-! A private stochastic encoder and binary decoder give a point of the
classical trit polytope. Shared randomness also preserves membership. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Trit
open MeasureTheory
noncomputable section

/-- Draw one value independently for every possible local input in advance.
Each entry of the table depends on just one such value. -/
private theorem presample {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (w : I → A → ℝ) (hw : ∀ k a, 0 ≤ w k a) (hs : ∀ k, ∑ a, w k a = 1)
    (key : Fin 4 → Fin 3 → I) (g : Fin 4 → Fin 3 → A → ℝ)
    (h : ∀ x : I → A, (fun i j => g i j (x (key i j))) ∈ poly) :
    (fun i j => ∑ a, w (key i j) a * g i j a) ∈ poly := by
  let p (x : I → A) := ∏ k, w k (x k)
  have hn (x : I → A) : 0 ≤ p x := Finset.prod_nonneg fun k _ => hw k _
  have ht : ∑ x, p x = 1 := by
    unfold p
    rw [← Fintype.prod_sum (κ := fun _ => A) w]
    simp [hs]
  have eq : (fun i j => ∑ a, w (key i j) a * g i j a) =
      ∑ x : I → A, p x • (fun i j => g i j (x (key i j))) := by
    funext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    let f (k : I) (a : A) := w k a * if k = key i j then g i j a else 1
    have fact (x : I → A) : (∏ k, f k (x k)) = p x * g i j (x (key i j)) := by
      unfold f
      rw [Finset.prod_mul_distrib]
      simp [p]
    simp_rw [← fact]
    rw [← Fintype.prod_sum (κ := fun _ => A) f, Finset.prod_eq_single (key i j)]
    · simp [f]
    · intro k _ hk
      simp [f, hk, hs]
    · simp
  rw [eq]
  exact (convex_convexHull ℝ _).sum_mem (fun x _ => hn x) ht (fun x _ => h x)

/-- The decoder can answer + with an arbitrary probability for each
message and question. Presampling gives deterministic response tables. -/
theorem decoder_mem (a : Encoder) (q : Fin 3 → Fin 3 → ℝ)
    (hq : ∀ m j, q m j ∈ Set.Icc (0 : ℝ) 1) :
    (fun i j => q (a i) j) ∈ poly := by
  let w (k : Fin 3 × Fin 3) (b : Bool) := if b then q k.1 k.2 else 1 - q k.1 k.2
  have hn (k : Fin 3 × Fin 3) (b : Bool) : 0 ≤ w k b := by
    cases b
    · exact sub_nonneg.mpr (hq _ _).2
    · exact (hq _ _).1
  have hs (k : Fin 3 × Fin 3) : ∑ b, w k b = 1 := by
    simp [w]
  have h := presample w hn hs (fun i j => (a i, j)) (fun _ _ b => if b then 1 else 0)
    (fun x => play_mem a (fun m j => x (m, j)))
  simpa [Fintype.sum_bool, w] using h

/-- A stochastic encoder sends message m with probability r i m.
The receiver's probability of answering + is q m j. -/
def stochastic (r : Fin 4 → Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) : Table :=
  fun i j => ∑ m, r i m * q m j

theorem stochastic_mem (r : Fin 4 → Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ)
    (hr : ∀ i m, 0 ≤ r i m) (hs : ∀ i, ∑ m, r i m = 1)
    (hq : ∀ m j, q m j ∈ Set.Icc (0 : ℝ) 1) :
    stochastic r q ∈ poly :=
  presample r hr hs (fun i _ => i) (fun _ j m => q m j) (fun a => decoder_mem a q hq)

/-- Any shared probability law on integrable tables in the polytope
has its mean in the same polytope. -/
theorem shared_mem {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → Table} (hf : Integrable f μ)
    (h : ∀ᵐ x ∂μ, f x ∈ poly) : (∫ x, f x ∂μ) ∈ poly :=
  (convex_convexHull ℝ vertices).integral_mem
    (Monitor.compact_hull vertices_finite.isCompact).isClosed h hf

/-- Conversely every point of the polytope is attainable by drawing a
shared seed with at most thirteen deterministic encoding/decoding pairs. -/
theorem mixture_iff (P : Table) : P ∈ poly ↔ ∃ n : ℕ, n ≤ 13 ∧
    ∃ (w : Fin n → ℝ) (a : Fin n → Encoder) (b : Fin n → Decoder),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧ P = ∑ k, w k • play (a k) (b k) := by
  constructor
  · intro h
    rw [poly, Monitor.finite_hull] at h
    simp only [Set.mem_iUnion, exists_prop] at h
    obtain ⟨n, hn, ⟨w, z⟩, ⟨⟨hw, hs⟩, hz⟩, rfl⟩ := h
    rw [Finset.mem_range, table_dimension] at hn
    have ex (k : Fin n) : ∃ x : Encoder × Decoder, play x.1 x.2 = z k := hz k
    choose x hx using ex
    refine ⟨n, by omega, w, fun k => (x k).1, fun k => (x k).2, hw, hs, ?_⟩
    simp only [hx]
  · rintro ⟨n, _, w, a, b, hw, hs, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hs
      (fun i _ => play_mem (a i) (b i))

end
end Birrell.Trit
