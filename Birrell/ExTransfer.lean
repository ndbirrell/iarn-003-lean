module

public import Birrell.ExCert

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

variable {e r K : ℝ}

theorem pure_transfer (hi : e < 1/2)
    (hk : 0 < K) (h : ∀ z ∈ feasible, r ≤ K*defect e z + loss z)
    {P : Mat} {O : Fin 3 → Mat} {D : Fin 4 → Mat}
    (hp : IsStarProjection P) (hr : P.rank ≤ 2)
    (ho : ∀ j, BinaryObservable (O j)) (hd : NullExclusion D)
    {A : Matrix ι (Fin 4) ℂ} (ha : WeightedFour A) :
    r ≤ K * slack e (projectorCost P (A*Aᴴ)) (pureScore A O) +
      matchLoss (fun i => (4:ℂ) • pureLetters A i) D := by
  obtain ⟨q,a,b,V,hs,he⟩ := gram_spectrum ha
  obtain ⟨T,ht,f,g⟩ := transport hs.nn he
  let X := frame V (spec q a b)
  have hx : WeightedFour X := by
    rw [diag_weighted,show Xᴴ*X = _ from frame_gram V hs.nn,← he]
    exact diag_weighted.mp ha
  have hc : projectorCost J (X*Xᴴ) ≤ projectorCost P (A*Aᴴ) :=
    (J_cost V hs).le.trans (plane_bound hs ht hp hr f).1
  let W := fun j => Tᴴ * O j * T
  have eq : pureScore X W = pureScore A O := by
    have u (j) : response (pureLetters X) W j = response (pureLetters A) O j := by
      rw [response,response,← f,cmp_walsh,compression_pairing];rfl
    simp only [pureScore,u]
  obtain ⟨F,hF,hl⟩ := compress_three (X:=X) ht (by rw [show T*X=A from f]; exact g) hd
  rw [show T*X=A from f] at hl
  have v : r ≤ K * slack e (projectorCost J (X*Xᴴ)) (pureScore X W) +
      matchLoss (letters4 X) F :=
    h (X,W,F) ⟨hx,fun j => (ho j).compress ht,hF⟩
  rw [hl,eq] at v
  apply v.trans
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ hk.le
  unfold slack
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

omit [DecidableEq ι] in
theorem loss_average {α : Type} [Fintype α] {v : α → ℝ} {A : α → Matrix ι (Fin 4) ℂ}
    {ρ : Fin 4 → Mat} (mix : ∀ i, withPrior ρ i = ∑ x, (v x : ℂ) • pureLetters (A x) i)
    (D : Fin 4 → Mat) :
    matchLoss ρ D = ∑ x,v x * matchLoss (fun i => (4:ℂ) • pureLetters (A x) i) D := by
  have m (i) : ρ i = ∑ x,(v x : ℂ) • ((4:ℂ) • pureLetters (A x) i) := by
    calc
      _ = (4:ℂ) • withPrior ρ i := by rw [withPrior,smul_smul];norm_num
      _ = _ := by rw [mix,Finset.smul_sum];exact Finset.sum_congr rfl fun x _ => smul_comm _ _ _
  simp only [matchLoss,m,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]

theorem lift_cert (lo : 0 ≤ e) (hi : e < 1/2) {k : ℝ} (hk : 0 < k)
    (h : ∀ z ∈ feasible, r ≤ k*defect e z + loss z) :
    ∀ (ν : Budget) c p l, trial ν .three e c p l → r ≤ k*slack e c p+l := by
  intro ν c p l t
  obtain ⟨d,ρ,P,O,D,hρ,hp,rank,ho,hd,_,rfl,rfl,rfl⟩ := t
  obtain ⟨v,A,nn,hv,ha,mix⟩ := simultaneous_refinement hρ
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => mul_le_mul_of_nonneg_left
    (pure_transfer hi hk h hp rank.le ho ⟨hd.1,hd.2.1,hd.2.2 rfl⟩ (ha x)) (nn x))
  rw [← Finset.sum_mul,hv,one_mul] at sum
  rw [success,as_margin lo hi.le,paper_cost_eq,margin_average hv mix,loss_average mix]
  simp only [pureScore,as_margin lo hi.le,mul_add,Finset.sum_add_distrib] at sum
  rw [Finset.mul_sum]
  simpa only [mul_left_comm k] using sum

theorem trial_slope (lo : 0 ≤ e) (hi : e < 1/2) (hr : 0 < r) (lt : r < L3 e) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ν : Budget) c p l, trial ν .three e c p l → r ≤ K*slack e c p+l := by
  obtain ⟨k,hk,h⟩ := compact_slope lo hi hr lt
  refine ⟨k,hk,fun ν c p l t => ?_⟩
  obtain ⟨d,ρ,P,O,D,hρ,hp,rank,ho,hd,_,rfl,rfl,rfl⟩ := t
  obtain ⟨v,A,nn,hv,ha,mix⟩ := simultaneous_refinement hρ
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => mul_le_mul_of_nonneg_left
    (pure_transfer hi hk h hp rank.le ho ⟨hd.1,hd.2.1,hd.2.2 rfl⟩ (ha x)) (nn x))
  rw [← Finset.sum_mul,hv,one_mul] at sum
  rw [success,as_margin lo hi.le,paper_cost_eq,margin_average hv mix,loss_average mix]
  simp only [pureScore,as_margin lo hi.le,mul_add,Finset.sum_add_distrib] at sum
  rw [Finset.mul_sum]
  simpa only [mul_left_comm k] using sum

theorem strategy_slope {ν : Budget} {p l : ℝ} (h : strategy ν .three e p l)
    (lo : 0 ≤ e) (hi : e < 1/2) (hr : 0 < r) (lt : r < L3 e) :
    ∃ k : ℝ, 0 < k ∧ r ≤ k*(R e-p)+l := by
  obtain ⟨k,hk,t⟩ := trial_slope lo hi hr lt
  have z := h.support hi.le (r:=r) (s:=1) hk.le (by simpa using t ν)
  have := C_pos lo hi.le
  exact ⟨k*(12*C e),by positivity,by linarith⟩

end
end Birrell.Decode
