module

public import Birrell.LatDefs

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}

/-- Orthonormal columns spanning the given plane. -/
theorem frame {P : M d d} (hp : IsStarProjection P) (hr : P.rank = 2) :
    ∃ T : M d 2, Tᴴ*T=1 ∧ T*Tᴴ=P := by
  obtain ⟨V,h⟩ := sorted_projector hp
  rw [hr] at h
  have he := P.rank_le_card_width
  rw [hr,Fintype.card_fin] at he
  let i : Fin 2 → Fin d := Fin.castLE he
  let J : M d 2 := (1 : M d d).submatrix id i
  have a : Jᴴ*J=1 := by
    ext j k
    simp [J,Matrix.mul_apply,Matrix.one_apply,i]
  have b : J*Jᴴ = Matrix.diagonal (fun k => (if k.val < 2 then (1:ℂ) else 0)) := by
    ext k l
    have cases2 (k : Fin d) : k.val < 2 ↔ k = i 0 ∨ k = i 1 := by
      simp only [i,Fin.ext_iff,Fin.val_castLE]
      norm_num
      omega
    have n : i 0 ≠ i 1 := by simp [i]
    simp only [J,Matrix.mul_apply,Fin.sum_univ_two,submatrix_apply,id_eq,conjTranspose_apply,
      Matrix.one_apply,diagonal_apply,cases2]
    by_cases h0 : k=i 0
    · subst k; simp [n,eq_comm]
    by_cases h1 : k=i 1
    · subst k; simp [n.symm,eq_comm]
    simp [h0,h1]
  refine ⟨(V : M d d)*J,?_,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (V : M d d)ᴴ,
      show (V : M d d)ᴴ*V=1 from V.property.1,Matrix.one_mul,a]
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (V : M d d),b,h,leading,spectralMat]
    simp [apply_ite Complex.ofReal]

private def spin (v : Fin 3 → ℝ) : M 2 2 :=
  !![(v 0:ℂ), (v 1:ℂ) + (v 2:ℂ)*Complex.I;
    (v 1:ℂ) - (v 2:ℂ)*Complex.I, -(v 0:ℂ)]

private theorem normal (D : Fin 2 → M 2 2) :
    ∃ H : M 2 2, H.IsHermitian ∧ H.trace=0 ∧ H≠0 ∧ ∀ j, (H*D j).trace.re=0 := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v i => (spin v*D i).trace.re
      map_add' := by
        intro v w
        have e : spin (v+w) = spin v + spin w := by
          ext i j;fin_cases i <;> fin_cases j <;> simp [spin] <;> ring
        funext i
        rw [e,Matrix.add_mul,trace_add];rfl
      map_smul' := by
        intro a v
        have e : spin (a • v) = (a:ℂ) • spin v := by
          ext i j;fin_cases i <;> fin_cases j <;> simp [spin] <;> ring
        funext i
        rw [e,Matrix.smul_mul,trace_smul]
        simp [Complex.mul_re] }
  have ne : ¬Function.Injective f := by
    intro inj
    have k := LinearMap.finrank_le_finrank_of_injective inj
    norm_num at k
  unfold Function.Injective at ne
  push Not at ne
  obtain ⟨v,w,h,n⟩ := ne
  refine ⟨spin (v-w),?_,?_,?_,fun i => congrFun (show f (v-w)=0 by rw [map_sub,h,sub_self]) i⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [spin,sub_eq_add_neg]
  · simp [spin,trace,Fin.sum_univ_two]
  · intro e
    apply n
    have a := congrArg (fun H : M 2 2 => (H 0 0).re) e
    have b := congrArg (fun H : M 2 2 => (H 0 1).re) e
    have c := congrArg (fun H : M 2 2 => (H 0 1).im) e
    simp [spin] at a b c
    funext i;fin_cases i <;> simp_all [sub_eq_zero]

theorem planar (B : Fin 3 → M 2 2) (tr : ∀ i, (B i).trace=1) :
    ∃ V : unitary (M 2 2), ∀ j,
      (((V : M 2 2)ᴴ * B j * V) 0 0).re = (((V : M 2 2)ᴴ * B 0 * V) 0 0).re := by
  obtain ⟨H,a,t,n,h⟩ := normal (fun j => B j.succ - B 0)
  let V := a.eigenvectorUnitary
  let s := a.eigenvalues
  have r : H=spectralMat V s := spectral_rep a
  have ss : s 0+s 1=0 := by
    rw [r,spectral_trace,Fin.sum_univ_two] at t;exact_mod_cast t
  have ne : s 0 ≠ s 1 := by
    intro e
    have z : s = 0 := by funext j;fin_cases j <;> simp <;> linarith
    apply n; rw [r,z];simp [spectralMat]
  refine ⟨V,?_⟩
  intro j
  induction j using Fin.cases with
  | zero => rfl
  | succ j =>
    let A := B j.succ-B 0
    let U : M 2 2 := V
    have c : (Uᴴ*A*U).trace = 0 := by
      rw [trace_mul_cycle,show U*Uᴴ=1 from V.property.2,Matrix.one_mul]
      simp [A,tr]
    have z : (H*A).trace.re=0 := h j
    rw [r,spectralMat,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (V : M 2 2),Matrix.mul_assoc] at z
    change (Matrix.diagonal (fun i => (s i:ℂ)) * (Uᴴ*A*U)).trace.re = 0 at z
    simp [trace,Fin.sum_univ_two,Complex.mul_re] at z
    have p := congrArg Complex.re c
    simp [trace,Fin.sum_univ_two] at p
    have k : ((Uᴴ*A*U) 0 0).re=0 := by
      apply (mul_eq_zero.mp (show (s 0-s 1)*((Uᴴ*A*U) 0 0).re=0 by
        linear_combination z - s 1*p)).resolve_left (sub_ne_zero.mpr ne)
    simp only [A,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,Complex.sub_re,sub_eq_zero] at k
    exact k

theorem oriented (B : Fin 3 → M 2 2) (tr : ∀ i, (B i).trace=1) :
    ∃ (V : M 2 2) (a : ℝ), Vᴴ*V=1 ∧ V*Vᴴ=1 ∧ 1/2 ≤ a ∧
      ∀ j, ((Vᴴ * B j * V) 0 0).re = a := by
  obtain ⟨V,h⟩ := planar B tr
  let U : M 2 2 := V
  let a := ((Uᴴ * B 0 * U) 0 0).re
  have s : Uᴴ * U = 1 := V.property.1
  have t : U * Uᴴ = 1 := V.property.2
  rcases le_total (1/2) a with l|l
  · exact ⟨U,a,s,t,l,h⟩
  let F : M 2 2 := !![0,1;1,0]
  have f : Fᴴ = F := by ext i j; fin_cases i <;> fin_cases j <;> simp [F]
  have ff : F*F=1 := by ext i j;fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨U*F,1-a,?_,?_,by linarith,?_⟩
  · rw [conjTranspose_mul,f,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,s,Matrix.one_mul,ff]
  · rw [conjTranspose_mul,f,← Matrix.mul_assoc,Matrix.mul_assoc U F,ff,Matrix.mul_one,t]
  intro j
  have q : (Uᴴ * B j * U).trace = 1 := by rw [trace_mul_cycle,t,Matrix.one_mul,tr]
  have e := congrArg Complex.re q
  simp [trace,Fin.sum_univ_two] at e
  rw [conjTranspose_mul,f,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (B j),
      ← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ]
  have swap (X : M 2 2) : (F*(X*F)) 0 0 = X 1 1 := by simp [Matrix.mul_apply,Fin.sum_univ_two,F]
  rw [swap]
  have j0 : ((Uᴴ * B j * U) 0 0).re = a := h j
  linarith only [j0,e]

end
end Birrell.Lat
