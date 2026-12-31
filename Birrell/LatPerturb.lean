module

public import Birrell.LatData

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section


variable {d : ℕ}
local notation "Mat" => M d d
variable {ρ σ : Fin 4 → M d d} {P : M d d} {t : Fin 4 → ℝ} {q r : ℝ}
variable (h : Projected ρ P σ t q)

private theorem flipH (A B : Mat) : hs A B = hs B A := by
  rw [hs,hs,← Complex.conj_re (Aᴴ*B).trace,← Complex.star_def,
    ← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]

private theorem subH (A B C : Mat) : hs A (B-C) = hs A B-hs A C := by
  rw [hs,hs,hs,Matrix.mul_sub,trace_sub,Complex.sub_re]

private theorem scH (A B : Mat) (x : ℝ) :
    hs A ((x:ℂ) • B) = x*hs A B := by
  simp [hs,trace_smul,Complex.mul_re]

private theorem diagH (A B : Mat) : sqF (A-B) = sqF A - 2*hs A B + sqF B := by
  unfold sqF
  rw [subH,flipH _ A,subH,flipH (A-B) B,subH,flipH B A]
  ring

private theorem avgH (A : Mat) (f : Fin 4 → Mat) :
    hs A (avg f) = (∑ i, hs A (f i))/4 := by
  simp only [hs,avg,Matrix.mul_smul,Matrix.mul_sum,trace_smul,trace_sum,smul_eq_mul,
    Complex.mul_re,Complex.re_sum]
  norm_num;ring

private theorem partH (A : Mat) (f : Fin 4 → Mat) (j : Fin 3) :
    |hs A (part f j)| ≤ (∑ i, |hs A (f i)|)/4 := by
  have e := fun i => abs_le.mp (le_refl |hs A (f i)|)
  have t : hs A (part f j) = walsh (fun i => hs A (f i)) j/4 := by
    fin_cases j <;> norm_num [part,hs,walsh,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,
      trace_smul,trace_add,trace_sub,Complex.mul_re] <;> ring
  rw [t,Fin.sum_univ_four,abs_le]
  fin_cases j <;> norm_num [walsh] <;> constructor <;>
    linarith only [e 0,e 1,e 2,e 3]

private theorem pos_square {A : Mat} (p : A.PosSemidef) :
    sqF A ≤ A.trace.re ^ 2 := by
  let b := p.isHermitian.eigenvalues
  have n (i) : 0 ≤ b i := p.eigenvalues_nonneg i
  rw [sqF,hs,p.isHermitian.eq,spectral_rep p.isHermitian,spectral_mul,spectral_trace,
    spectral_trace,Complex.ofReal_re,Complex.ofReal_re,sq,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => n j) (Finset.mem_univ i)) (n i)

private def cen (P A : Mat) : Mat := A - ((A.trace.re/2:ℝ):ℂ) • P

include h in
private theorem cen_inner {A B : Mat} (u : P*A=A) (v : P*B=B) :
    hs (cen P A) (cen P B) = hs A B - A.trace.re * B.trace.re / 2 := by
  have c : hs P A = A.trace.re := by rw [hs,show Pᴴ=P from h.plane.isSelfAdjoint,u]
  have e : hs P B = B.trace.re := by rw [hs,show Pᴴ=P from h.plane.isSelfAdjoint,v]
  have s : hs P P = 2 := by
    rw [hs,show Pᴴ=P from h.plane.isSelfAdjoint,show P*P=P from h.plane.isIdempotentElem,
      projection_rank_trace h.plane,h.rank]
    norm_num
  unfold cen
  rw [subH,scH,flipH _ B,subH,scH,flipH (A - _) P,subH,scH,c,s,flipH B A,flipH B P,e]
  ring

include h in
private theorem avg_bound {K : Mat} (u : P*K=K) (p : K.PosSemidef)
    (hr : 0 ≤ r) (lo : r < 1/4) (rs : 2*sqF (avg σ) = 1+r^2) :
    hs K (avg σ) ≤ 5/8 * K.trace.re := by
  have v : P*avg σ=avg σ := by simp [avg,Matrix.mul_sum,h.inside]
  have b : (avg σ).trace.re=1 := by
    simp only [avg,trace_smul,trace_sum,fun i => (h.normed i).2]
    norm_num
  have a := frob_cs (cen P K) (cen P (avg σ))
  rw [cen_inner h u v,sqF,sqF,cen_inner h u u,cen_inner h v v,b] at a
  change _ ≤ (sqF K - _)*(sqF (avg σ) - _) at a
  have n := (Complex.nonneg_iff.mp p.trace_nonneg).1
  have l : sqF (avg σ)-1*1/2 ≤ 1/32 := by nlinarith
  have d : (hs K (avg σ) - K.trace.re*1/2)^2 ≤ (K.trace.re^2/2)*(1/32) := by
    apply a.trans
    apply mul_le_mul _ l _ (by positivity)
    · linarith only [pos_square p]
    · linarith only [rs,sq_nonneg r]
  have e := le_of_sq_le_sq (b:=K.trace.re/8) (by linarith only [d] :
    (hs K (avg σ)-K.trace.re*1/2)^2 ≤ (K.trace.re/8)^2) (by positivity)
  linarith only [e]

private theorem project_pair {A B R : Mat} (a : R.IsHermitian) (b : R*R=R) :
    hs (A*R) (B*R) = (Aᴴ*B*R).trace.re := by
  rw [hs,conjTranspose_mul,a.eq,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ B,trace_mul_comm,
    Matrix.mul_assoc,b]

include h in
private theorem cross_term {X : Mat} (u : P*X=X) (v : X*(1-P)=X) (i : Fin 4) :
    |hs X (ρ i)| ≤ Real.sqrt (hs (X*Xᴴ) (σ i)) * Real.sqrt (t i) := by
  let R := ρ i
  let Q := 1-P
  let K := X*Xᴴ
  have a : R.IsHermitian := (h.dens i).1.isHermitian
  have b : R*R=R := h.pureR i
  have p : K.PosSemidef := posSemidef_self_mul_conjTranspose X
  have s : P*K=K := by unfold K;rw [← Matrix.mul_assoc,u]
  have e : K*P=K := right_fixed p.isHermitian h.plane.isSelfAdjoint s
  have l : 0 ≤ hs K (σ i) := by
    rw [hs,p.isHermitian.eq]
    exact pairing_nonneg p (h.normed i).1
  have x := frob_cs (Xᴴ * R) (Q * R)
  rw [sqF,sqF,project_pair a b,project_pair a b,project_pair a b,
    conjTranspose_conjTranspose,show Qᴴ=Q from h.plane.one_sub.isSelfAdjoint,
    show Q*Q=Q from h.plane.one_sub.isIdempotentElem,v,show (Q*R).trace.re=t i from h.exterior i] at x
  have f : hs X (ρ i) = (X*R).trace.re := by rw [flipH,hs,a.eq,trace_mul_comm]
  have k : (X*Xᴴ*R).trace.re = (1-t i)*hs K (σ i) := by
    rw [← scH,← h.compress,hs,p.isHermitian.eq,← Matrix.mul_assoc,← Matrix.mul_assoc,e,
      trace_mul_comm _ P,← Matrix.mul_assoc P K,s]
  rw [k] at x
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,f,mul_pow,Real.sq_sqrt l,Real.sq_sqrt (h.tn i)]
  exact x.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left l (sub_le_self _ (h.tn i))) (h.tn i))

include h in
private theorem cross_estimate {X : Mat} (u : P*X=X) (v : X*(1-P)=X)
    (hr : 0 ≤ r) (lo : r < 1/4) (rs : 2*sqF (avg σ) = 1+r^2) (j : Fin 3)
    (e : X = P*part ρ j*(1-P)) : sqF X ≤ 5*q/8 := by
  let K := X*Xᴴ
  have p : K.PosSemidef := posSemidef_self_mul_conjTranspose X
  have s : P*K=K := by unfold K;rw [← Matrix.mul_assoc,u]
  have l (i) : 0 ≤ hs K (σ i) := by
    rw [hs,p.isHermitian.eq]
    exact pairing_nonneg p (h.normed i).1
  have g := avg_bound h s p hr lo rs
  have y : K.trace.re = sqF X := by rw [sqF,hs,trace_mul_comm]
  rw [avgH,y] at g
  have id : hs X (part ρ j) = sqF X := by
    have ux : Xᴴ*P=Xᴴ := by
      simpa only [conjTranspose_mul,show Pᴴ=P from h.plane.isSelfAdjoint] using
        congrArg Matrix.conjTranspose u
    have vx : (1-P)*Xᴴ = Xᴴ := by
      simpa only [conjTranspose_mul,show (1-P)ᴴ=1-P from h.plane.one_sub.isSelfAdjoint] using
        congrArg Matrix.conjTranspose v
    unfold sqF
    conv_rhs => arg 2;rw [e]
    rw [hs,hs,← Matrix.mul_assoc,← Matrix.mul_assoc,ux,trace_mul_comm _ (1-P),
      ← Matrix.mul_assoc,vx]
  have z := partH X ρ j
  rw [id,abs_of_nonneg (frob_nn X)] at z
  have k : 4*sqF X ≤ ∑ i, Real.sqrt (hs K (σ i)) * Real.sqrt (t i) :=
    le_trans (by linarith only [z] : 4*sqF X ≤ ∑ i, |hs X (ρ i)|)
      (Finset.sum_le_sum fun i _ => cross_term h u v i)
  have b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (hs K (σ i))) (fun i => Real.sqrt (t i))
  simp only [Real.sq_sqrt (l _),Real.sq_sqrt (h.tn _),h.cost] at b
  have a := (pow_le_pow_left₀ (by have := frob_nn X;positivity) k 2).trans b
  have nn : 0 ≤ q := by linarith only [h.cost,Finset.sum_nonneg (s:=Finset.univ) (fun i _ => h.tn i)]
  by_contra! bad
  nlinarith only [a,mul_le_mul_of_nonneg_right g nn,
    mul_pos (sub_pos.mpr bad) (by linarith : 0 < sqF X)]

include h in
private theorem weighted_abs (D : Mat) (j : Fin 3) {c : ℝ}
    (b : ∀ i, |hs D (σ i)| ≤ c) :
    |hs D (part (tint t σ) j)| ≤ c*q := by
  apply (partH _ _ _).trans
  have p (i) : |hs D (tint t σ i)| ≤ t i*c := by
    rw [tint,scH,abs_mul,abs_of_nonneg (h.tn i)]
    exact mul_le_mul_of_nonneg_left (b i) (h.tn i)
  have w := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => p i)
  rw [← Finset.sum_mul,h.cost] at w
  linarith only [w]

include h in
private theorem compress_part (j : Fin 3) :
    P*part ρ j*P = part σ j-part (tint t σ) j := by
  have u i : P*ρ i*P = σ i - tint t σ i := by
    rw [h.compress,tint,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  fin_cases j <;>
    simp [part,walsh,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,u,smul_sub] <;>
    abel

include h in
private theorem centered_bound (j : Fin 3) (i : Fin 4) :
    |hs (part σ j) (σ i)| ≤ Real.sqrt (2*sqF (part σ j))/2 := by
  let B := part σ j
  have l : P*B=B := by
    unfold B
    fin_cases j <;> simp [part,walsh,Matrix.mul_add,Matrix.mul_sub,h.inside]
  have z : B.trace.re = 0 := by
    unfold B
    fin_cases j <;> simp [part,walsh,trace_smul,trace_add,trace_sub,fun i => (h.normed i).2]
  have b : (σ i).trace.re = 1 := by rw [(h.normed i).2];rfl
  have p : sqF (σ i) = 1 := by rw [sqF,hs,(h.normed i).1.isHermitian.eq,h.pureS,b]
  have n := frob_cs (cen P B) (cen P (σ i))
  rw [cen_inner h l (h.inside i),sqF,sqF,cen_inner h l l,cen_inner h (h.inside i) (h.inside i),
    z,b,← sqF,← sqF,p] at n
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,div_pow,Real.sq_sqrt (by have := frob_nn B;change 0 ≤ 2*sqF B;positivity)]
  change hs B (σ i)^2 ≤ 2*sqF B/2^2
  linarith only [n]

theorem perturb {d : ℕ} {ρ σ : Fin 4 → M d d} {P : M d d} {t : Fin 4 → ℝ} {q r : ℝ}
    (h : Projected ρ P σ t q) (hr : 0 ≤ r) (lo : r < 1/4) (rs : 2 * sqF (avg σ) = 1 + r^2)
    (j : Fin 3) :
    let k := 2*sqF (part σ j)
    let A := P*part ρ j*P
    let x := sqF (P*part ρ j*(1-P))
    ∃ a b : ℝ, 2*sqF A + 8*x = k+a+b+8*x ∧ |a| ≤ 2*Real.sqrt k*q ∧
      |b| ≤ 2*q^2 ∧ 0 ≤ x ∧ x ≤ 5*q/8 := by
  intro k A x
  let B := part σ j
  let D := part (tint t σ) j
  have e : A = B-D := compress_part h j
  refine ⟨-4*hs B D,2*sqF D,?_,?_,?_,frob_nn _,?_⟩
  · rw [e,diagH];unfold k B;ring
  · rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have n : |hs B D| ≤ Real.sqrt k/2*q := weighted_abs h B j (centered_bound h j)
    linarith only [n]
  · have n := frob_nn D
    have w (i) : |hs D (σ i)| ≤ Real.sqrt (sqF D) := by
      have p := frob_cs D (σ i)
      have l : sqF (σ i) = 1 := by
        rw [sqF,hs,(h.normed i).1.isHermitian.eq,h.pureS,(h.normed i).2];rfl
      rw [l,mul_one] at p
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs];exact p)
    have v : |sqF D| ≤ Real.sqrt (sqF D)*q := weighted_abs h D j w
    rw [abs_of_nonneg n] at v
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [v,Real.sq_sqrt n,sq_nonneg (Real.sqrt (sqF D)-q)]
  · refine cross_estimate h ?_ ?_ hr lo rs j rfl
    · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,show P*P=P from h.plane.isIdempotentElem]
    · rw [Matrix.mul_assoc,show (1-P)*(1-P)=1-P from h.plane.one_sub.isIdempotentElem]

end
end Birrell.Lat

