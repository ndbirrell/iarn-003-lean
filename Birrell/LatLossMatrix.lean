module

public import Birrell.LatBasis
public import Birrell.LatLossBound

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section


variable {d : ℕ}
local notation "Mat" => M d d

variable {N R Q A B D : M d d}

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

private theorem pos_square {A : Mat} (p : A.PosSemidef) :
    sqF A ≤ A.trace.re ^ 2 := by
  let b := p.isHermitian.eigenvalues
  have n (i) : 0 ≤ b i := p.eigenvalues_nonneg i
  rw [sqF,hs,p.isHermitian.eq,spectral_rep p.isHermitian,spectral_mul,spectral_trace,
    spectral_trace,Complex.ofReal_re,Complex.ofReal_re,sq,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => n j) (Finset.mem_univ i)) (n i)


private theorem mul_est (A B : Mat) : sqF (Aᴴ*B) ≤ sqF A*sqF B := by
  have h := frob_cs (A*Aᴴ) (B*Bᴴ)
  have a := posSemidef_self_mul_conjTranspose A
  have b := posSemidef_self_mul_conjTranspose B
  have q : hs (A*Aᴴ) (B*Bᴴ) = sqF (Aᴴ*B) := by
    rw [hs,a.isHermitian.eq,sqF,hs,conjTranspose_mul,conjTranspose_conjTranspose,
      ← Matrix.mul_assoc _ B Bᴴ,trace_mul_comm _ Bᴴ]
    simp only [Matrix.mul_assoc]
  rw [q] at h
  have u := mul_le_mul (pos_square a) (pos_square b) (frob_nn _) (sq_nonneg _)
  rw [trace_mul_comm A,trace_mul_comm B,← mul_pow] at u
  exact le_of_sq_le_sq (h.trans u) (mul_nonneg (frob_nn A) (frob_nn B))

private theorem mul_sq (A B : Mat) : sqF (A*B) ≤ sqF A*sqF B := by
  have h := mul_est Aᴴ B
  rw [conjTranspose_conjTranspose] at h
  have q : sqF Aᴴ = sqF A := by rw [sqF,sqF,hs,hs,conjTranspose_conjTranspose,trace_mul_comm]
  rwa [q] at h

private theorem proj_sq (n : IsStarProjection N) (a : IsStarProjection A) :
    sqF (N*A) = (N*A).trace.re := by
  rw [sqF,hs,conjTranspose_mul,show Aᴴ=A from a.isSelfAdjoint,
    show Nᴴ=N from n.isSelfAdjoint,Matrix.mul_assoc,← Matrix.mul_assoc N N,
    show N*N=N from n.isIdempotentElem,trace_mul_comm,Matrix.mul_assoc,
    show A*A=A from a.isIdempotentElem]

private theorem axis_rank (n : IsStarProjection N) (t : N.trace.re=1) (e : D.PosSemidef)
    (C : Mat) :
    (N*D*N*C).trace.re = (N*D).trace.re * (N*C).trace.re := by
  let U := N*D*N
  let p := (N*D).trace.re
  have nn : N*N=N := n.isIdempotentElem
  have n' : Nᴴ=N := n.isSelfAdjoint
  have u : U.PosSemidef := by simpa only [n',U] using e.mul_mul_conjTranspose_same N
  have a : U.trace.re=p := by unfold U;rw [trace_mul_comm,← Matrix.mul_assoc,nn]
  have b : hs U N=p := by rw [hs,u.isHermitian.eq,show U*N=U by unfold U;rw [Matrix.mul_assoc,nn],a]
  have m : hs N N=1 := by rw [hs,n',nn,t]
  have z : sqF (U-(p:ℂ) • N) ≤ 0 := by
    rw [diagH,scH,b]
    simp only [sqF]
    rw [scH,flipH ((p:ℂ) • N) N,scH,m]
    have d := pos_square u
    rw [a,sqF] at d
    linarith only [d]
  have k := frob_cs C (U - (p:ℂ) • N)
  rw [subH,scH,flipH C U,flipH C N] at k
  have d := sq_eq_zero_iff.mp (le_antisymm (k.trans (mul_nonpos_of_nonneg_of_nonpos (frob_nn _) z))
    (sq_nonneg _))
  have v := sub_eq_zero.mp d
  rw [hs,hs,u.isHermitian.eq,n'] at v
  exact v

private theorem block_square (n : IsStarProjection N) (r : IsStarProjection R)
    (e : D.PosSemidef) : sqF (N*D*R) = (N*D*R*D).trace.re := by
  have nn : N*N=N := n.isIdempotentElem
  have rr : R*R=R := r.isIdempotentElem
  rw [sqF,hs,trace_mul_comm,conjTranspose_mul,conjTranspose_mul,e.isHermitian.eq,
    show Rᴴ=R from r.isSelfAdjoint,show Nᴴ=N from n.isSelfAdjoint]
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (N*D) R,rr,← Matrix.mul_assoc,
    trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,nn]

private theorem block_est (n : IsStarProjection N) (nt : N.trace.re=1)
    (r : IsStarProjection R) (c : IsStarProjection Q) (s : N+R+Q=1)
    (e : D.PosSemidef) (ec : (1-D).PosSemidef) :
    sqF (N*D*Q) + (N*D).trace.re ^ 2 + sqF (N*D*R) ≤ (N*D).trace.re := by
  let S := CFC.sqrt D
  have pos : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have ss : S*S=D := CFC.sqrt_mul_sqrt_self _ e.nonneg
  have p : (D-D*D).PosSemidef := by
    have m := ec.mul_mul_conjTranspose_same S
    rw [pos.isHermitian.eq,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,ss] at m
    have b : S*D*S=D*D := by rw [← ss];simp only [Matrix.mul_assoc]
    rwa [b] at m
  have l := pairing_nonneg (star_pos n) p
  rw [Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_re] at l
  have h : (N*D*(N+R+Q)*D).trace.re = (N*D*D).trace.re := by rw [s,Matrix.mul_one]
  rw [Matrix.mul_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,
    trace_add,trace_add,Complex.add_re,Complex.add_re,axis_rank n nt e] at h
  rw [block_square n c e,block_square n r e]
  linarith only [l,h]

private theorem effect_est (n : IsStarProjection N) (r : IsStarProjection R)
    (e : D.PosSemidef) : sqF (N*D*R) ≤ (N*D).trace.re * (R*D).trace.re := by
  let S := CFC.sqrt D
  have pos : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have ss : S*S=D := CFC.sqrt_mul_sqrt_self _ e.nonneg
  have t (A : Mat) (a : IsStarProjection A) : sqF (S*A) = (A*D).trace.re := by
    rw [sqF,hs,conjTranspose_mul,show Aᴴ=A from a.isSelfAdjoint,pos.isHermitian.eq,
      Matrix.mul_assoc,← Matrix.mul_assoc S S,ss,trace_mul_comm,Matrix.mul_assoc,
      show A*A=A from a.isIdempotentElem,trace_mul_comm]
  have b := mul_est (S*N) (S*R)
  rw [t _ n,t _ r,conjTranspose_mul,pos.isHermitian.eq,show Nᴴ=N from n.isSelfAdjoint,
    ← Matrix.mul_assoc,Matrix.mul_assoc N S S,ss] at b
  exact b

private theorem pair_final (a : IsStarProjection A) (B C : Mat) :
    hs (B*A) (C*A) = (Bᴴ*C*A).trace.re := by
  rw [hs,conjTranspose_mul,show Aᴴ=A from a.isSelfAdjoint,
    Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ C,trace_mul_comm,
    Matrix.mul_assoc,show A*A=A from a.isIdempotentElem]

private theorem match_est (n : IsStarProjection N) (nt : N.trace.re=1)
    (a : IsStarProjection A) (e : D.PosSemidef) :
    (N*D*A).trace.re^2 ≤ (N*D).trace.re * (N*A).trace.re * (D*A).trace.re := by
  let S := CFC.sqrt D
  have pos : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have ss : S*S=D := CFC.sqrt_mul_sqrt_self _ e.nonneg
  have b := frob_cs (S*N*A) (S*A)
  have i : (S*N)ᴴ*S=N*D := by
    rw [conjTranspose_mul,pos.isHermitian.eq,show Nᴴ=N from n.isSelfAdjoint,Matrix.mul_assoc,ss]
  have j : (S*N)ᴴ*(S*N) = N*D*N := by rw [← Matrix.mul_assoc,i]
  rw [sqF,sqF,pair_final a,pair_final a,pair_final a,i,j,pos.isHermitian.eq,
    ss,axis_rank n nt e] at b
  exact b

private theorem off_est (n : IsStarProjection N) (r : IsStarProjection R)
    (a : IsStarProjection A) (D : Mat) :
    (N*D*R*A).trace.re ^ 2 ≤ (N*A).trace.re * (sqF (N*D*R) * (R*A).trace.re) := by
  have x : N*(N*D*R)=N*D*R := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,show N*N=N from n.isIdempotentElem]
  have b := frob_cs (N*A) (N*D*R*A)
  rw [pair_final a,show Nᴴ=N from n.isSelfAdjoint,x,proj_sq n a] at b
  have l := mul_sq (N*D*R) (R*A)
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (N*D) R,show R*R=R from r.isIdempotentElem,
    proj_sq r a] at l
  have p := frob_nn (N*A)
  rw [proj_sq n a] at p
  exact b.trans (mul_le_mul_of_nonneg_left l p)

/-- Error amplitudes measured on the normalized selected state. -/
private theorem letter {z t q : ℝ} (n : IsStarProjection N) (nt : N.trace.re=1)
    (r : IsStarProjection R) (v : IsStarProjection Q) (s : N+R+Q=1)
    (a : IsStarProjection A) (e : D.PosSemidef)
    (hz : 0 ≤ z) (hu : z ≤ 1) (hp : t < 1) (ht : t ≤ 4*q)
    (tn : (N*A).trace.re = (1-t)*((1+z)/2))
    (tr : (R*A).trace.re = (1-t)*((1-z)/2)) (tq : (Q*A).trace.re = t) :
    let p := (N*D).trace.re
    let c := Real.sqrt (sqF (N*D*R))
    let w := sqF (N*D*Q)
    let d := Real.sqrt ((1+z)/2)*(1-t)
    let g := (N*D*A).trace.re/d
    let h := -(N*D*Q*A).trace.re/d
    g^2 * (1-4*q) ≤ p*(D*A).trace.re ∧ h^2 * (1-4*q) ≤ w*t ∧
      Real.sqrt ((1+z)/2)*p - Real.sqrt ((1-z)/2)*c ≤ g+h := by
  intro p c w d g h
  have ki := sub_pos.mpr hp
  have zn : 0 < (1+z)/2 := by linarith
  have dp : 0 < d := by unfold d;positivity
  have dn : d^2 = ((1+z)/2)*(1-t)^2 := by unfold d;rw [mul_pow,Real.sq_sqrt zn.le]
  have scale (x b : ℝ) (h : x^2 ≤ (N*A).trace.re*b) :
      (x/d)^2*(1-4*q) ≤ b := by
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ht 1) (sq_nonneg _))
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos dp),dn]
    rw [tn] at h
    linarith only [mul_le_mul_of_nonneg_right h ki.le]
  refine ⟨scale _ _ ?_,scale _ _ ?_,?_⟩
  · unfold p
    linarith only [match_est n nt a e]
  · rw [neg_sq,← tq]
    exact off_est n v a D
  have m : |(N*D*R*A).trace.re| ≤ d * (Real.sqrt ((1-z)/2)*c) := by
    apply le_of_sq_le_sq _ (by unfold c;positivity)
    unfold c
    rw [sq_abs,mul_pow,dn,mul_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt (frob_nn _)]
    have u := off_est n r a D
    rw [tn,tr] at u
    linarith only [u]
  have l : (N*D*(N+R+Q)*A).trace.re = (N*D*A).trace.re := by rw [s,Matrix.mul_one]
  rw [Matrix.mul_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,
    trace_add,trace_add,Complex.add_re,Complex.add_re,axis_rank n nt e,tn] at l
  have i : Real.sqrt ((1+z)/2) * d = (1-t)*((1+z)/2) := by
    unfold d;rw [← mul_assoc,← sq,Real.sq_sqrt zn.le,mul_comm]
  unfold g h p
  rw [← add_div,le_div_iff₀ dp]
  linarith only [l, (abs_le.mp m).1,
    congrArg (fun x => (N*D).trace.re*x) i]

/-- The loss estimate for the normalized projections, with input zero
omitted. All three measured blocks are handled in the original dimension. -/
theorem matrix_loss {d : ℕ} {ρ σ : Fin 4 → M d d} {P : M d d} {t : Fin 4 → ℝ}
    {q z : ℝ} {T : M d 2} {D : Fin 4 → M d d}
    (h : Projected ρ P σ t q) (a : Axis P σ z T) (sm : q ≤ 1/200)
    (l : NullExclusion D) (om : D 0 = 0) :
    u (min z (1/3)) - q/2 - 2*Real.sqrt (q/3) ≤ Real.sqrt (matchLoss ρ D) := by
  obtain ⟨N,n,nt,np,ns⟩ := axis_effect h a
  let R := P-N
  let Q := 1-P
  have pn : N*P=N := right_fixed n.isSelfAdjoint h.plane.isSelfAdjoint np
  have r : IsStarProjection R := by
    constructor
    · change (P-N)*(P-N)=P-N
      rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,pn,np,
        show N*N=N from n.isIdempotentElem,show P*P=P from h.plane.isIdempotentElem]
      abel
    · change (P-N)ᴴ=P-N
      rw [conjTranspose_sub,show Pᴴ=P from h.plane.isSelfAdjoint,show Nᴴ=N from n.isSelfAdjoint]
  have tr : R.trace.re=1 := by
    unfold R
    rw [trace_sub,Complex.sub_re,nt,projection_rank_trace h.plane,h.rank]
    norm_num
  have tn : N.trace.re=1 := by rw [nt];rfl
  have one : N+R+Q=1 := by unfold R Q;abel
  have val (i : Fin 3) :
      (N*ρ i.succ).trace.re = (1-t i.succ)*((1+z)/2) := by
    have e := congrArg (fun X => (N*X).trace.re) (h.compress i.succ)
    change (N*(P*ρ i.succ*P)).trace.re = _ at e
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,pn,trace_mul_comm _ P,← Matrix.mul_assoc,np] at e
    rw [e]
    simp [trace_smul,Complex.mul_re,ns]
  have val' (i : Fin 3) :
      (R*ρ i.succ).trace.re = (1-t i.succ)*((1-z)/2) := by
    have e := h.exterior i.succ
    rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,(h.dens i.succ).2,Complex.one_re] at e
    rw [show R=P-N from rfl,Matrix.sub_mul,trace_sub,Complex.sub_re,val]
    linarith only [e]
  let E := fun i : Fin 3 => D i.succ
  have complete : ∑ i, E i = 1 := by
    have e := l.2.1
    rw [Fin.sum_univ_succ,om,zero_add] at e
    exact e
  have comp (i : Fin 3) : (1-E i).PosSemidef := by
    apply nonneg_iff_posSemidef.mp
    rw [← complete]
    exact sub_nonneg.mpr (Finset.single_le_sum (fun j _ => (l.1 j.succ).nonneg) (Finset.mem_univ i))
  let p := fun i => (N*E i).trace.re
  let rr := fun i => (R*E i).trace.re
  let c := fun i => Real.sqrt (sqF (N*E i*R))
  let v := fun i => sqF (N*E i*Q)
  let t' := fun i : Fin 3 => t i.succ
  let m := fun i => (E i*ρ i.succ).trace.re
  let d' := fun i => Real.sqrt ((1+z)/2)*(1-t' i)
  let g := fun i => (N*E i*ρ i.succ).trace.re/d' i
  let b := fun i => -(N*E i*Q*ρ i.succ).trace.re/d' i
  have hp : ∑ i, p i = 1 := by
    unfold p;rw [← Complex.re_sum,← trace_sum,← Matrix.mul_sum,complete,Matrix.mul_one,tn]
  have hr : ∑ i, rr i = 1 := by
    unfold rr;rw [← Complex.re_sum,← trace_sum,← Matrix.mul_sum,complete,Matrix.mul_one,tr]
  have hm : matchLoss ρ D = ∑ i, m i := by
    rw [matchLoss,Fin.sum_univ_succ,om,Matrix.zero_mul,trace_zero,Complex.zero_re,zero_add]
  have hq : 0 ≤ q := by
    linarith only [h.cost,Finset.sum_nonneg (s:=Finset.univ) (fun i _ => h.tn i)]
  have ht : ∑ i,t' i ≤ 4*q := by
    rw [← h.cost,Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (h.tn 0)
  rw [hm]
  refine loss_bound (p:=p) (r:=rr) (c:=c) (v:=v) (t:=t') (g:=g) (h:=b)
    hq sm a.lo (axis_hi h a) hp hr ht ?_
  intro i
  have e : (E i).PosSemidef := l.1 _
  have u := h.dens i.succ
  have k : IsStarProjection (ρ i.succ) := ⟨h.pureR _,u.1.isHermitian⟩
  have d : t i.succ ≤ 4*q := by
    rw [← h.cost]
    exact Finset.single_le_sum (fun j _ => h.tn j) (Finset.mem_univ _)
  have eq : c i ^ 2 = sqF (N*E i*R) := Real.sq_sqrt (frob_nn _)
  refine ⟨pairing_nonneg (star_pos n) e,pairing_nonneg (star_pos r) e,Real.sqrt_nonneg _,
    frob_nn _,h.tn _,pairing_nonneg e u.1,?_,?_,?_⟩
  · rw [eq]
    exact effect_est n r e
  · rw [eq]
    exact block_est n tn r h.plane.one_sub one e (comp i)
  · exact letter n tn r h.plane.one_sub one k e a.lo (axis_hi h a)
      (by linarith only [sm,d]) d (val i) (val' i) (h.exterior _)

end
end Birrell.Lat

